# OEIS A212334 · 四字母平衡词计数的五次幂同余

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Solved**

第 89 条调度记录从 1,646 个尚未抽过的 T1/T2 声明中筛出 880 个优先候选，按三选一规则抽中 A212334 的第一个猜想。同轮候选另有 A117545 和 Lebesgue–Nagell 问题。[调度档案](../../state/PORTFOLIO.json) · [锁定原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/212334.lean)

Peter Bala 于 2021 年提出，对每个素数 $p≥5$，都有 $a(p)≡1\pmod {p^5}$。对 $n>0$，$a(n)$ 是 $0≤k<n$ 时 $\binom nk\binom{n-1}k\binom{n+k-1}k^2$ 的和，且 $a(0)=1$。本卡仅抽到素数指标命题。[序列及原评论](https://oeis.org/A212334) · [本仓声明](A212334Source.lean)

```lean
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    a p % (p ^ 5) = 1
```

**已有证明。** Tanner Clary 的公开仓库给出 Peter Bala 两个猜想的 Lean 证明；项目署名说明记载，Clary 负责指导和维护，Jetski 使用 Gemini 3 Pro 进行数学研究与形式化。我们固定其提交 a44dee6，从第一个定理追出 8 个所需的定义和引理，在本仓版本上复验。rbajaj5 的研究稿也给出了素数指标的五次幂同余及逐项展开。该结果已有在先证明。[Clary 的证明](https://github.com/tanclary/oeis-a212334-palomar/blob/a44dee67cab478f440f3162e0a4bedce73b1b918/OeisA212334/Solution.lean) · [作者署名说明](https://github.com/tanclary/oeis-a212334-palomar/blob/a44dee67cab478f440f3162e0a4bedce73b1b918/formalization.yaml) · [Bala 超同余研究记录](https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/A212334EnhancedPrimeCongruence.md)

**逐项探测。** 在 $5≤p≤499$ 的全部 93 个素数上，程序按整数递推计算三个二项式因子。21,438 个非零指标的求和项逐一通过局部展开和对称配对检查；93 个总和模 $p^5$ 都余 1。两个被题干排除的素数分别给出 $a(2)=9$、$a(3)=163$，模各自五次幂均不余 1。[复算程序](probe.py) · [按素数输出](results.json)

**数学路线。** 写 $u=k^{-1}$，逆元取在模 $p^5$ 中。对于 $1≤k<p$，四个二项式因子的乘积可按 $p$ 展开，首两项为 $-p^3u^3+p^4u^4$。将指标 $k$ 与 $p-k$ 配对后，两项合计 $5p^4u^4$。当 $p=5$ 时系数已被 $p^5$ 整除；当 $p≥7$ 时需用有限域中四次幂倒数和为零来完成相消。项目同时尝试将局部展开、配对和有限域求和分开验证。

该批次的全库构建核对了 18 项锁定声明和 307 个 Lean 文件，清点 5,362 个模块所属定理常量，取得 5,395 项公理输出。[本次逐项内核记录](../../state/audits/2026-11-29-a212334-candidate.txt)

## Adversarial Review

四项复审均通过。审稿人核对了 OEIS 中首字母固定的四字母平衡词、二项式和的归一化及其下标。最小允许素数给出 $a(5)=87501=1+28·5^5$；原声明要求的每个素数均由同一全称定理覆盖。Clary 已发布 Lean 证明，另有公开的初等证明。这里记录该证明在锁定工具链上的移植与复验。[独立意见](REFEREE.md) · [署名判决](review.json)

Grade: Known-Formalized

目标 `OeisA212334.conjecture_1` 的公理输出为 `[propext, Classical.choice, Quot.sound]`。在本仓根目录复核签审收据可运行 `python engine/referee_kernel.py --root . verify --attempt 244c113e867cb557efe9`，输出 `OeisA212334.conjecture_1 same 5395 reports`。签名原文中的本机路径含一个转义字符，复现时工作目录取本仓根目录。[内核收据](../../state/referee-kernel/244c113e867cb557efe9.json) · [全库审计](../../state/audits/2026-11-29-a212334-candidate.txt)
