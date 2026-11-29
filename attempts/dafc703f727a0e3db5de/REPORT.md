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

一般归约的关键一步是：若某个素因子 p 在 n 中的指数为最大值 e≥2，整除条件推出 p^(e−1) 整除 e。唯一可能为 p=e=2。随后 n=4m 且 m 为奇数；φ(m) 整除 2m−1 迫使 φ(m) 为奇数，故 m=1。剩下的无平方因子情形就是 Lehmer 的问题。本轮尚未把整个归约提交给 Lean，检测的数值上限也不能排除更大的见证。 [A051903 题目来源](https://oeis.org/A051903)
