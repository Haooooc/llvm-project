//===- bolt/Passes/OutliningPass.cpp - Simple Implementation --------------===//

#include "bolt/Passes/OutliningPass.h"
#include "bolt/Core/BinaryContext.h"
#include "bolt/Core/BinaryFunction.h"
#include "bolt/Core/BinaryBasicBlock.h"
#include "bolt/Core/MCPlusBuilder.h"
#include "bolt/Core/MCPlus.h"
#include "llvm/MC/MCRegisterInfo.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Debug.h"
#include "llvm/ADT/Hashing.h"
#include "llvm/MC/MCExpr.h"
#include <map>
#include <numeric>
#include <algorithm>

#define DEBUG_TYPE "outlining"

using namespace llvm;
using namespace bolt;

namespace {

// 获取操作码名字
StringRef getOpName(const BinaryContext &B, unsigned Op) {
  return StringRef(B.InstPrinter->getOpcodeName(Op));
}

// 找寄存器
MCPhysReg getReg(const BinaryContext &B, StringRef N) {
  const MCRegisterInfo *R = B.MRI.get();
  for (unsigned i = 0; i < R->getNumRegs(); ++ i) {
    if (StringRef(R->getName(i)).equals_insensitive(N)) return (MCPhysReg)i;
  }
  return 0;
}

// 获取 LR
MCPhysReg getLinkReg(const BinaryContext &B) {
  if (B.isAArch64()) {
    MCPhysReg R = getReg(B, "x30");
    if (!R) R = getReg(B, "lr");
    return R;
  }
  return 0;
}

// 检查是否写了栈 (Stack Write)
bool checkWrite(const BinaryContext &B, const MCInst &I) {
  auto &MIB = *B.MIB;
  const MCInstrDesc &D = B.MII->get(I.getOpcode());
  MCPhysReg SP = MIB.getStackPointer();
  MCPhysReg FP = MIB.getFramePointer();

  for (unsigned k = 0; k < D.getNumDefs(); ++k) {
    const MCOperand &O = I.getOperand(k);
    if (O.isReg()) {
      unsigned R = O.getReg();
      if (R == SP || R == FP || 
          B.MRI->isSubRegisterEq(SP, R) || B.MRI->isSubRegisterEq(FP, R)) {
        return true;
      }
    }
  }
  if (D.mayStore()) {
    for (const auto &O : I) {
      if (O.isReg()) {
        unsigned R = O.getReg();
        if (R == SP || R == FP || 
            B.MRI->isSubRegisterEq(SP, R) || B.MRI->isSubRegisterEq(FP, R)) 
          return true;
      }
    }
  }
  return false;
}

// 检查是否用了 [sp, #imm]
bool checkUse(const BinaryContext &B, const MCInst &I) {
  MCPhysReg SP = B.MIB->getStackPointer();
  bool SpObj = false, ImmObj = false;
  for (const auto &O : I) {
    if (O.isReg() && O.getReg() == SP) SpObj = true;
    if (O.isImm()) ImmObj = true;
  }
  return SpObj && ImmObj;
}

// 检查指令是否不可外联
bool badInst(const BinaryContext &B, const MCInst &I) {
  auto &MIB = *B.MIB;
  auto &MIA = *B.MIA;
  unsigned Op = I.getOpcode();
  StringRef N = getOpName(B, Op);

  if (Op == 0 || MIB.isPseudo(I) || MIB.isCFI(I) ||
      MIA.isReturn(I) || MIA.isBranch(I)) return true;

  if (B.isAArch64()) {
    if (N.equals_insensitive("ADR") || N.equals_insensitive("ADRP")) return true;
    if (N.starts_with_insensitive("LDR") && N.contains_insensitive("_LIT")) return true;
  }

  if (N.contains("LDRH") || N.contains("ldrh") || 
      N.contains("LDRB") || N.contains("ldrb")) return true;

  MCPhysReg FP = MIB.getFramePointer();
  MCPhysReg LR = getLinkReg(B);
  MCPhysReg SP = MIB.getStackPointer();
  const MCInstrDesc &D = B.MII->get(Op);

  bool SpTouched = false;
  for (unsigned k = 0; k < I.getNumOperands(); ++k) {
    const MCOperand &O = I.getOperand(k);
    if (!O.isReg()) continue;
    unsigned R = O.getReg();

    if (R == FP || B.MRI->isSubRegisterEq(FP, R)) return true;
    if (R == LR || B.MRI->isSubRegisterEq(LR, R)) return true;

    if (R == SP || B.MRI->isSubRegisterEq(SP, R)) {
      SpTouched = true;
      if (k < D.getNumDefs()) return true; 
    }
  }

  if (SpTouched) {
    if (!D.mayLoad() && !D.mayStore()) return true;
    bool HasImm = false;
    for (const auto &O : I) if (O.isImm()) HasImm = true;
    if (!HasImm) return true;
  }

  return false;
}

// 简单哈希
uint64_t fastHash(const BinaryContext &B, const MCInst &I) {
  std::string S;
  llvm::raw_string_ostream OS(S);
  B.InstPrinter->printInst(&I, 0, "", *B.STI, OS);
  std::string Key = getOpName(B, I.getOpcode()).str() + "::" + OS.str();
  return std::hash<std::string>{}(Key);
}

// 获取 Scale (1, 4, 8, 16)
int getScale(const BinaryContext &B, const MCInst &I) {
  StringRef N = getOpName(B, I.getOpcode());
  if (N.starts_with_insensitive("LDP") || N.starts_with_insensitive("STP")) {
    if (N.contains("Xi")) return 8;
    if (N.contains("Wi")) return 4;
    if (N.contains("Qi")) return 16;
    if (N.contains("Di")) return 8;
    if (N.contains("Si")) return 4;
  }
  if (N.starts_with_insensitive("LDR") || N.starts_with_insensitive("STR")) {
    if (N.contains("Xui")) return 8;
    if (N.contains("Wui")) return 4;
    if (N.contains("Qui")) return 16;
    if (N.starts_with_insensitive("LDUR") || N.starts_with_insensitive("STUR")) return 1;
  }
  return 1;
}

// 查找 Opcode ID
unsigned getOpID(const BinaryContext &B, StringRef N) {
  for (unsigned i = 0; i < B.MII->getNumOpcodes(); ++ i) {
    if (StringRef(B.InstPrinter->getOpcodeName(i)) == N) return i;
  }
  return 0;
}

// 检查 LR 是否已保存
bool isLRSaved(BinaryContext &BC, BinaryBasicBlock *BB, size_t Point) {
  BinaryFunction *BF = BB->getFunction();
  
  // 检查是否越过 RET (类似参考代码逻辑)
  bool SeenRet = false;
  for (const BinaryBasicBlock &CurBB : *BF) {
    for (size_t i = 0; i < CurBB.size(); ++i) {
      if (BC.MIA->isReturn(CurBB.getInstructionAtIndex(i))) {
        SeenRet = true;
        if (&CurBB == BB && Point > i) return false; // 在 RET 后，不安全
        break;
      }
    }
    if (&CurBB == BB) break; 
    if (SeenRet) return false; // 在含 RET 的块之后，不安全
  }

  const BinaryBasicBlock &Entry = *BF->begin();
  bool IsEntry = (BB == &Entry);
  size_t Limit = IsEntry ? Point : Entry.size();
  MCPhysReg LR = getLinkReg(BC);

  for (size_t i = 0; i < Limit; ++i) {
    if (i >= Entry.size()) break;
    const MCInst &I = Entry.getInstructionAtIndex(i);
    
    // 检查 Store/Push 是否含 LR
    if (BC.MIB->isPush(I) || BC.MII->get(I.getOpcode()).mayStore()) {
      for (const auto &O : I) {
        if (O.isReg() && O.getReg() == LR) return true;
      }
    }
    // 遇到 Call/Terminator 终止
    if (BC.MIA->isTerminator(I) || BC.MIA->isCall(I)) {
      if (IsEntry) return false;
    }
  }
  return false;
}

// 判断是否需要 KeepStatus
bool needKeepStatus(BinaryContext &BC, BinaryBasicBlock *BB, size_t Start) {
  BinaryFunction *BF = BB->getFunction();
  bool Leaf = true; // 默认假设叶子
  
  // 检查是否真叶子 (无 Call)
  if (BF && !BF->empty()) {
    for (const auto &B : *BF) {
      for (const auto &I : B) {
        if (BC.MIA->isCall(I)) { Leaf = false; break; }
      }
      if (!Leaf) break;
    }
  }

  bool Injected = BF->isInjected();
  bool CallerLeaf = Leaf && !Injected;
  
  bool Safe = isLRSaved(BC, BB, Start);
  
  if (!Safe) CallerLeaf = true;
  return CallerLeaf;
}

bool isLeaf(const BinaryContext &BC, const BinaryFunction *F) {
  if (!F || F->empty()) return true;
  for (const auto &BB : *F) {
    for (const auto &I : BB) {
      if (BC.MIA->isCall(I)) return false;
    }
  }
  return true;
}

} // namespace

// ===========================================================================
// 类实现
// ===========================================================================

// 1. 扫描寻找 Chunk
std::vector<OutliningPass::Chunk> OutliningPass::findChunks(BinaryContext &BC, size_t Len) {
  std::vector<Chunk> Out;
  Out.reserve(4096);

  std::vector<BinaryFunction *> FList;
  auto addF = [&](auto &Set) {
    for (auto &E : Set) {
      BinaryFunction *F = nullptr;
      if constexpr (std::is_pointer_v<std::decay_t<decltype(E)>>) F = E;
      else F = &E.second;
      if (F && F->isSimple() && !F->isIgnored()) FList.push_back(F);
    }
  };
  addF(BC.getBinaryFunctions());
  addF(BC.getInjectedBinaryFunctions());

  for (BinaryFunction *F : FList) {
    for (BinaryBasicBlock &BB : *F) {
      if (BB.size() < Len) continue;
      std::vector<MCInst> Body(BB.begin(), BB.end());

      for (size_t i = 0; i <= Body.size() - Len; ++i) {
        Chunk C;
        C.Func = F;
        C.BB = &BB;
        C.Start = i;
        C.Size = Len;
        C.Body.reserve(Len);

        bool isSafe = true;
        bool Stack = false;

        for (size_t k = 0; k < Len; ++k) {
          const MCInst &I = Body[i + k];
          if (badInst(BC, I)) { isSafe = false; break; }
          
          if (BC.MIA->isCall(I)) {
            bool Conflict = false;
            for (int back = 1; back <= 16; ++back) {
              if ((int)(i + k) < back) break;
              if (checkWrite(BC, Body[i + k - back])) { Conflict = true; break; }
            }
            if (Conflict) { isSafe = false; break; }
          }
          if (checkUse(BC, I)) Stack = true;
          C.Body.push_back(I);
        }

        if (isSafe) {
          C.StackOp = Stack;
          C.ID = calcHash(C);
          // 判断是否需要状态保存
          C.NeedsKeepStatus = needKeepStatus(BC, &BB, i);
          Out.push_back(std::move(C));
        }
      }
    }
  }
  return Out;
}

// 2. 计算 Hash
uint64_t OutliningPass::calcHash(const Chunk &C) {
  BinaryContext &B = C.Func->getBinaryContext();
  std::string Raw;
  for (const auto &I : C.Body) {
    Raw += std::to_string(fastHash(B, I));
  }
  return std::hash<std::string>{}(Raw);
}

// 3. 检查重叠
bool OutliningPass::overlap(const Chunk &A, const Chunk &B) {
  if (A.Func != B.Func || A.BB != B.BB) return false;
  size_t A_End = A.Start + A.Size;
  size_t B_End = B.Start + B.Size;
  return std::max(A.Start, B.Start) < std::min(A_End, B_End);
}

// 4. 创建新函数
BinaryFunction *OutliningPass::createFunc(BinaryContext &BC, const Chunk &C) {
  static unsigned Count = 0;
  std::string N = "func_outline_" + std::to_string(++Count);

  BinaryFunction *F = BC.createInjectedBinaryFunction(N);
  if (!F) return nullptr;

  BC.registerNameAtAddress(N, 0, 0, 0);
  BinaryBasicBlock *BB = F->addBasicBlock();
  BB->setCFIState(0);

  for (const MCInst &I : C.Body) {
    if (BC.MIB->isCFI(I) || BC.MIB->isPseudo(I)) continue;
    MCInst NewI;
    NewI.setOpcode(I.getOpcode());
    for (const MCOperand &O : MCPlus::primeOperands(I)) {
      NewI.addOperand(O);
    }
    BB->addInstruction(std::move(NewI));
  }

  MCInst Ret;
  BC.MIB->createReturn(Ret);
  BB->addInstruction(std::move(Ret));
  return F;
}

void OutliningPass::addFunc(BinaryContext &BC, BinaryFunction *F) {
  if (!F) return;
  F->setSimple(true);
}

// 6. 栈修正 (Fix Stack)
void OutliningPass::fixStack(BinaryFunction *F, bool IsKeepStatus) {
  if (!F || F->empty()) return;

  BinaryContext &B = F->getBinaryContext();
  BinaryBasicBlock &BB = F->front();
  auto &MIB = *B.MIB;
  MCPhysReg SP = MIB.getStackPointer();

  // 根据调用方式决定修正量
  int64_t StackSize = IsKeepStatus ? 32 : 16;

  for (BinaryBasicBlock &Blk : *F) {
    for (MCInst &I : Blk) {
      if (!B.MII->get(I.getOpcode()).mayLoad() && 
          !B.MII->get(I.getOpcode()).mayStore()) continue;

      int S = getScale(B, I);
      if (S == 0 || StackSize % S != 0) continue;

      int64_t Add = StackSize / S;
      for (unsigned i = 0; i < I.getNumOperands(); ++i) {
        const MCOperand &O = I.getOperand(i);
        if (O.isReg() && O.getReg() == SP) {
          if (i + 1 < I.getNumOperands()) {
            MCOperand &Off = I.getOperand(i + 1);
            if (Off.isImm()) {
              Off.setImm(Off.getImm() + Add);
              break;
            }
          }
        }
      }
    }
  }

  MCPhysReg FP = MIB.getFramePointer();
  MCPhysReg LR = getLinkReg(B);
  unsigned PushOp = getOpID(B, "STPXpre");
  unsigned PopOp = getOpID(B, "LDPXpost");

  // 插入 Prologue
  if (PushOp) {
    MCInst Push;
    Push.setOpcode(PushOp);
    Push.addOperand(MCOperand::createReg(SP));
    Push.addOperand(MCOperand::createReg(FP));
    Push.addOperand(MCOperand::createReg(LR));
    Push.addOperand(MCOperand::createReg(SP));
    Push.addOperand(MCOperand::createImm(-2));
    BB.insertInstruction(BB.begin(), std::move(Push));
  }

  // 插入 Epilogue
  if (PopOp) {
    MCInst Pop;
    Pop.setOpcode(PopOp);
    Pop.addOperand(MCOperand::createReg(SP));
    Pop.addOperand(MCOperand::createReg(FP));
    Pop.addOperand(MCOperand::createReg(LR));
    Pop.addOperand(MCOperand::createReg(SP));
    Pop.addOperand(MCOperand::createImm(2));
    
    auto It = BB.end();
    if (!BB.empty() && B.MIA->isReturn(BB.back())) {
      It = std::prev(BB.end());
    }
    BB.insertInstruction(It, std::move(Pop));
  }
}

// 7. 执行替换 (Do Replace)
void OutliningPass::Replace(BinaryContext &BC, const std::vector<Job> &Jobs) {
  if (Jobs.empty()) return;

  std::map<BinaryBasicBlock *, std::vector<Job>> Map;
  for (const auto &J : Jobs) Map[J.Ref->BB].push_back(J);

  unsigned PushOp = getOpID(BC, "STPXpre");
  unsigned PopOp = getOpID(BC, "LDPXpost");
  MCPhysReg FP = BC.MIB->getFramePointer();
  MCPhysReg SP = BC.MIB->getStackPointer();
  MCPhysReg LR = getLinkReg(BC);

  for (auto &Pair : Map) {
    BinaryBasicBlock *BB = Pair.first;
    auto &List = Pair.second;

    std::sort(List.begin(), List.end(), [](const Job &A, const Job &B) {
      return A.Ref->Start > B.Ref->Start;
    });

    size_t Last = std::numeric_limits<size_t>::max();

    for (const auto &Task : List) {
      size_t S = Task.Ref->Start;
      size_t L = Task.Ref->Size;
      
      // 判断是否需要 KeepStatus
      bool NeedS = Task.Ref->NeedsKeepStatus;

      if (Last != std::numeric_limits<size_t>::max() && S + L > Last) continue;
      Last = S;

      MCInst Call;
      BC.MIB->createCall(Call, Task.NewF->getSymbol(), BC.Ctx.get());

      if (NeedS) {
        // --- 需要状态同步 ---
        MCInst Save, Rest;
        if (PushOp) {
          Save.setOpcode(PushOp);
          Save.addOperand(MCOperand::createReg(SP));
          Save.addOperand(MCOperand::createReg(FP));
          Save.addOperand(MCOperand::createReg(LR));
          Save.addOperand(MCOperand::createReg(SP));
          Save.addOperand(MCOperand::createImm(-2));
        }
        if (PopOp) {
          Rest.setOpcode(PopOp);
          Rest.addOperand(MCOperand::createReg(SP));
          Rest.addOperand(MCOperand::createReg(FP));
          Rest.addOperand(MCOperand::createReg(LR));
          Rest.addOperand(MCOperand::createReg(SP));
          Rest.addOperand(MCOperand::createImm(2));
        }

        *(BB->begin() + S) = Save;
        BB->insertInstruction(BB->begin() + S + 1, std::move(Call));
        BB->insertInstruction(BB->begin() + S + 2, std::move(Rest));
        
        if (L > 1) {
          size_t Del = S + 3;
          for (size_t k = 1; k < L; ++k) {
            if (Del < BB->size()) BB->eraseInstruction(BB->begin() + Del);
          }
        }

      } else {
        // --- 只需要 BL  ---
        *(BB->begin() + S) = Call; // 替换第一条

        if (L > 1) {
          size_t Del = S + 1; // 从第二条开始删
          for (size_t k = 1; k < L; ++k) {
            if (Del < BB->size()) BB->eraseInstruction(BB->begin() + Del);
          }
        }
      }
    }
  }
}

void OutliningPass::shrinkWrap(BinaryContext &BC, const std::vector<BinaryFunction *> &Funcs) {
  outs() << "Running Shrink Wrapping...\n";
  
  auto &MIB = *BC.MIB;
  MCPhysReg SP = MIB.getStackPointer();
  int64_t Rollback = -16; // 回退 16 字节 (撤销 Prologue 的栈分配)
  int Count = 0;

  for (BinaryFunction *F : Funcs) {
    if (!F || F->empty()) continue;

    // 1. 必须是单基本块
    if (F->size() != 1) continue;

    // 2. 必须是叶子函数 (否则不能删 LR 保存)
    if (!isLeaf(BC, F)) continue;

    BinaryBasicBlock *BB = &F->front();

    // 3. 长度检查：至少要有 Prologue + Epilogue + Ret = 3 条
    if (BB->size() < 3) continue;

    // 定位指令
    // 结构假设: [STP] ... [LDP] [RET]
    auto Prolog = BB->begin();              // 第一条 (STP)
    auto Epilog = std::prev(BB->end(), 2);  // 倒数第二条 (LDP)

    // 简单验证一下是不是我们生成的 STP/LDP (可选，但推荐)
    // 这里只做简单长度判断，直接执行删除
    
    // 1. 删除 Epilogue (先删后面的)
    BB->eraseInstruction(Epilog);

    // 2. 删除 Prologue
    BB->eraseInstruction(Prolog);

    // 3. 栈偏移回滚 (Rollback)
    for (MCInst &I : *BB) {
      if (!BC.MII->get(I.getOpcode()).mayLoad() && 
          !BC.MII->get(I.getOpcode()).mayStore()) continue;

      int S = getScale(BC, I);
      if (S == 0) continue; // 避免除零

      int64_t Val = Rollback / S; // -16 / Scale

      for (unsigned i = 0; i < I.getNumOperands(); ++i) {
        const MCOperand &O = I.getOperand(i);
        if (O.isReg() && O.getReg() == SP) {
          if (i + 1 < I.getNumOperands()) {
            MCOperand &Off = I.getOperand(i + 1);
            if (Off.isImm()) {
              Off.setImm(Off.getImm() + Val);
              break; 
            }
          }
        }
      }
    }
    Count++;
  }
  outs() << "  [ShrinkWrap] Optimized " << Count << " functions.\n";
}


// 8. 主入口
Error OutliningPass::runOnFunctions(BinaryContext &BC) {
  static bool Done = false;
  if (Done) return Error::success();
  Done = true;

  outs() << "Running OutliningPass (Simple Mode)...\n";

  for (size_t Len = 50; Len >= 2; --Len) {
    // ... 原有的查找和替换代码 ...
    std::vector<Chunk> All = findChunks(BC, Len);
    if (All.empty()) continue;

    std::vector<Job> Todo;
    size_t N = All.size();

    for (size_t i = 0; i < N; ++i) {
      if (All[i].Used) continue;
      All[i].Used = true;
      
      std::vector<Chunk*> Group;
      Group.push_back(&All[i]);
      unsigned Freq = 1;

      for (size_t j = i + 1; j < N; ++j) {
        Chunk &O = All[j];
        if (O.Used || All[i].ID != O.ID) continue;
        if (overlap(All[i], O)) continue;

        bool Bad = false;
        for (auto *Acc : Group) {
          if (overlap(*Acc, O)) { Bad = true; break; }
        }
        if (Bad) continue;

        O.Used = true;
        Group.push_back(&O);
        Freq++;
      }

      // --- 一致性检查 ---
      bool Consistent = true;
      if (Group.size() > 1 && Group[0]->StackOp) {
        bool FirstNeed = Group[0]->NeedsKeepStatus;
        for (size_t k = 1; k < Group.size(); ++k) {
          if (Group[k]->NeedsKeepStatus != FirstNeed) {
            Consistent = false;
            break;
          }
        }
      }

      if (!Consistent) {
        for (auto *C : Group) C->Used = false;
        continue;
      }

      int64_t Score = ((int64_t)Len - 1) * Freq - ((int64_t)Len + 3);

      if (Score > 0) {
        BinaryFunction *NewF = createFunc(BC, *Group[0]);
        if (NewF) {
          fixStack(NewF, Group[0]->NeedsKeepStatus);
          addFunc(BC, NewF);
          for (auto *C : Group) Todo.push_back({C, NewF});
          
          outs() << "  [Outline] F=" << NewF->getPrintName() 
                 << " L=" << Len << " n=" << Freq 
                 << " KeepStatus=" << Group[0]->NeedsKeepStatus << "\n";
        }
      } else {
        for (auto *C : Group) C->Used = false;
      }
    }

    if (!Todo.empty()) Replace(BC, Todo);
}

// 在所有长度处理完毕后，执行收缩包装
// 获取所有注入的函数进行优化
std::vector<BinaryFunction *> Injected = BC.getInjectedBinaryFunctions();
shrinkWrap(BC, Injected);

return Error::success();
}