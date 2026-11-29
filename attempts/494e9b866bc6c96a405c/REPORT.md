# A331631 · 贪心三倍数列

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Solved**

每一段从此前没有用过的最小正整数开始，然后连续乘以 3。第一次在后继数的十进制表示中再遇到这一段种子的数字串时，这一段结束。原题问依此规则能否构造一一列出所有正整数的数列。前三段分别从 1、2、4 开始。[固定原题及停止规则](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/331631.lean)

```lean
theorem conjecture :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k
```

本次定向复核 Chris Wiseman（wiseguy325）的公开证明。该提交包含贪心分块和自然数幂的数字两个通用模块。已在本实验固定的 Lean 版本上复现完整证明，并锁定原题及其五个规则定义。[作者的具体提交](https://github.com/google-deepmind/formal-conjectures/commit/1be242fff54d176a1b0d586233e0fbd4469179c1)

独立枚举前八个分段，得到 53 个不同的正整数，并逐段验证首次命中数字串的停止指数。[复算程序](verify.py)

## 为什么每个分段都会结束

由于 log(3)/log(10) 是无理数，对任意正种子 s，存在 e>0，使 s×3ᵉ 的十进制最高位数字串恰好从 s 开始。因此每一段都有最小停止指数。Lean 的 Nat.digits 以最低位在前，这里的列表后缀对应日常十进制写法的开头。贪心构造再证明不同段的值互不重复、每个正整数最终出现。三个模块均已在 Lean 4.33.1 编译通过。[数字重现](A331631DigitsPowers.lean) · [贪心构造](A331631GreedyBlock.lean) · [原题和前 17 项](A331631Permutation.lean)

全库构建后核验 13 份原题锁、1,675 项公理报告和 263 个 Lean 文件。另按三个模块的实际内核名称逐项核验 107 个定理常量，其中 47 个名称位于私有路径；这一步包括编译器生成的证明。[全库记录](../../state/audits/2026-11-29-greedy-permutation.txt) · [模块内逐项记录](../../state/audits/2026-11-29-greedy-owned-theorems.txt)

```text
'Nat.exists_digits_isSuffix_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nat.exists_greedyGeometricBlock_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA331631.conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Adversarial Review

停止指数须取首次命中，种子须是最小遗漏正整数，每一段都重复执行这两条规则。审稿人逐项检查了这些条件、十进制数字方向、各段互不重复及覆盖全部正整数。通用数字与贪心拼接引理来自 Chris Wiseman 的公开证明，另有先前提交过同题的记录。[Wiseman 的公开版本](https://github.com/google-deepmind/formal-conjectures/commit/1be242fff54d176a1b0d586233e0fbd4469179c1) · [OEIS 的题意](https://oeis.org/A331631)

Grade: Known-Formalized

审稿人 `/root/referee_evidence` 已核对新收据、声明及原始公理输出。四项审查均通过。核对目标为 `OeisA331631.conjecture`，与原声明的关系是 `same`。[完整独立意见](REFEREE.md) · [署名记录](review.json) · [原始内核输出](../../state/audits/2026-11-29-flagship-round1.txt) · [本题收据](../../state/referee-kernel/494e9b866bc6c96a405c.json)
