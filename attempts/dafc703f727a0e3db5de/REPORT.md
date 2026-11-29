# A051903 第一问 · 合数的欧拉函数整除条件

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Partial**

这里的 a(n) 是 n 的质因数分解中最大的指数。上游注释把大于 4 的问题归约到 Lehmer 欧拉函数问题。若 n 无平方因子，则 a(n)=1，整除条件化为 φ(n) 整除 n−1。相反方向必须排除某个最大指数至少为 2 的反例。这一归约提示研究重点是一般合数，短声明的初始 T1 评分已重估为 T4。 [固定原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/51903.lean#L69)

```lean
theorem conjecture1 :
    ∃ n : ℕ, 4 < n ∧ ¬ n.Prime ∧ n.totient ∣ (n - a n)
```

第 34 次状态更新从 1659 条符合条件的主线候选中，优先考虑命中题材规则的 891 条。三张候选为 `OeisA51903.conjecture1`、`SerreUniformity.serre_uniformity`、`WolstenholmePrime.wolstenholme_prime_infinite`，抽中了第 1 张。候选顺序、种子、选中位置和候选池摘要见[研究档案](../../state/PORTFOLIO.json)。

分别考察无平方因子、具有重复奇素因子以及 2 的幂次恰为 2 的整数，检验原形式化中的自然数减法和 n=4 的边界。

整数筛分逐一计算了 2 至 2,000,000 的最大指数和欧拉函数。超过 4 的合数中，原整除条件和 Lehmer 条件均无命中；两者在这一有限区间逐项一致。边界 n=4 满足 φ(4)=2 且 a(4)=2，正好说明原题为何排除 4。[重放脚本](exact_search.py) · [完整汇总](exact_search_results.json)

## 与 Lehmer 问题的点态等价

若最大指数 $e=a(n)\ge2$，取使 $p^e\mid n$ 的素因子。由 $\varphi(p^e)\mid\varphi(n)$ 得 $p^{e-1}\mid n-e$，同时 $p^{e-1}\mid n$，故 $p^{e-1}\mid e$。对 $e\ge3$，有 $p^{e-1}\ge 2^{e-1}\ge 2(e-1)>e$。剩余情形是 $p=e=2$，所以 $4\mid n$。若 $8\mid n$，则 $4=\varphi(8)\mid\varphi(n)$。否则 $n=4m$，其中 $m>1$ 为奇数，$\varphi(n)=2\varphi(m)$ 也被 4 整除。这两种情形都迫使 $4\mid n-2$，矛盾。相反，若 $\varphi(n)\mid n-1$，任何重复素因子都会同时整除 $n$ 与 $n-1$，所以 $n$ 无平方因子，$a(n)=1$。[指数与分解](PrimeExponentReduction.lean) · [整除与奇偶性](TotientExponentBridge.lean)

Lean 证明了每个 $n>4$ 上两个整除条件的双向等价，并单独排除了经典 Lehmer 问题中 $1<n\le4$ 的合数见证，因此两项原始存在性命题等价。这个归约来自固定上游对 Thomas Ordowski 问题的注释。合数见证的存在性仍开放。[归约证明](LehmerEquivalence.lean) · [上游 Lehmer 问题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/LehmerTotient.lean) · [OEIS A051903](https://oeis.org/A051903)

整库运行 `lake build` 及逐项公理审计通过，覆盖 248 个 Lean 文件、9 份原题锁和 1,553 项公理报告。[完整审计](../../state/audits/2026-11-29-families-and-equivalence.txt)

```text
'OeisA51903Bridge.target_dvd_iff_lehmer_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA51903Bridge.a051903_exists_iff_lehmer_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```
