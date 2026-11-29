# Erdős 951 · Beurling 广义素数的刚性

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Partial**

本题按有限支撑指数向量计数。两个不同向量即使生成同一个实数，也贡献两次。原题问，若这个计数函数与 x 的差为 o(log x)，生成序列是否必须逐项等于普通素数序列。该变体没有额外的乘积间距假设。 [固定原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/951.lean#L74)

```lean
theorem erdos_951.variants.beurling :
    ∀ a : ℕ → ℝ, IsBeurlingPrimes a →
      ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop] Real.log) →
      a = Nat.cast ∘ Nat.nth Nat.Prime
```

第 36 次状态更新从 1658 条符合条件的主线候选中，优先考虑命中题材规则的 890 条。三张候选为 `Erdos200.erdos_200`、`OeisA218656.conjecture_2`、`Erdos951.erdos_951.variants.beurling`，抽中了第 3 张。候选顺序、种子、选中位置和候选池摘要见[研究档案](../../state/PORTFOLIO.json)。

以普通素数作为对照，分别考察删去一个素数和插入一个合数生成元后的计数误差，保留指数向量的重数。

在普通素数之外加入生成元 4，每个不超过 X 的正整数至少给出一个指数向量；每个不超过 X/4 的正整数还给出一个 4 的指数为 1 的不同向量。总数至少为 ⌊X⌋+⌊X/4⌋，误差按 X 的量级增长。X=5000 时精确枚举得到 6664 个指数向量。这解释了一类改动为何不能产生反例。对任意实数生成序列的原猜想仍开放。[枚举脚本](boundary_demo.py) · [Erdős 1977 年原文，第 69 页](https://www.renyi.hu/~p_erdos/1977-27.pdf)

## 两组互不相交的指数向量

若 $a(0)=2$ 且 $a(2)=4$，在任意指数向量 $k$ 上，给坐标 0 加 2、给坐标 2 加 1，会得到两个不同向量。它们的乘积值都等于 $4 I_a(k)$，所以 $I_a(k)\le X/4$ 时二者都落在计数区间。对于有限向量集 $B$，如果每个向量在坐标 2 上为零，这两种平移的像不相交。每种平移都是单射，并集大小恰为 $2|B|$。将一般渐近误差条件转化为生成元唯一性仍是开放步骤。[Lean 源码](BeurlingCollision.lean)

整库运行 `lake build` 及逐项公理审计通过，覆盖 248 个 Lean 文件、9 份原题锁和 1,553 项公理报告。[完整审计](../../state/audits/2026-11-29-families-and-equivalence.txt)

```text
'Erdos951Boundary.collision_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos951Boundary.card_two_witness_families' depends on axioms: [propext, Classical.choice, Quot.sound]
```
