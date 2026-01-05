#ifndef BOLT_PASSES_OUTLINING_PASS_H
#define BOLT_PASSES_OUTLINING_PASS_H

#include "bolt/Passes/BinaryPasses.h"
#include "bolt/Core/BinaryFunction.h"
#include "bolt/Core/BinaryBasicBlock.h"
#include "llvm/MC/MCInst.h"
#include <vector>
#include <string>

namespace llvm {
namespace bolt {

class OutliningPass : public BinaryFunctionPass {
public:
  explicit OutliningPass() : BinaryFunctionPass(false) {}

  const char *getName() const override {
    return "outlining-pass";
  }

  Error runOnFunctions(BinaryContext &BC) override;

  // 简单命名：Chunk 代表一段代码块
  struct Chunk {
    BinaryFunction *Func = nullptr;
    BinaryBasicBlock *BB = nullptr;
    size_t Start = 0;
    size_t Size = 0;
    std::vector<MCInst> Body; // 指令体
    uint64_t ID = 0;          // 哈希值
    bool Used = false;        // 是否已标记
    bool StackOp = false;     // 是否操作栈
    bool NeedsKeepStatus = true; // 是否需要状态同步
  };

  // 简单命名：Job 代表一个替换任务
  struct Job {
    Chunk *Ref;           // 对应的数据块
    BinaryFunction *NewF; // 对应的外联函数
  };

private:
  // --- 简化后的辅助函数 ---

  // 扫描寻找所有可能的代码块
  std::vector<Chunk> findChunks(BinaryContext &BC, size_t Len);

  // 计算哈希
  uint64_t calcHash(const Chunk &C);

  // 检查重叠
  bool overlap(const Chunk &A, const Chunk &B);

  // 创建函数 (Make Function)
  BinaryFunction *createFunc(BinaryContext &BC, const Chunk &C);

  // 执行替换 (Do Replace)
  void Replace(BinaryContext &BC, const std::vector<Job> &Jobs);

  // 修复栈 (Fix Stack)
  void fixStack(BinaryFunction *F, bool IsKeepStatus);

  // 添加函数到系统
  void addFunc(BinaryContext &BC, BinaryFunction *F);

  //压缩函数
  void shrinkWrap(BinaryContext &BC, const std::vector<BinaryFunction *> &Funcs);
};

} // namespace bolt
} // namespace llvm

#endif