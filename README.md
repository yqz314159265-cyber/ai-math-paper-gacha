# AI Math Paper Gacha · 数学论文抽卡

> **AI-Generated Math Gacha Disclaimer**
>
> **100% AI 自动生成的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> Agent 为 OpenAI Codex（GPT-6）。抽签日期为 2026-11-27，最近验证于 2026-11-29，验证状态为 **Partial**。

## 抽卡记录

| 题号 | 方向 | 状态 | 结论 | Lean 入口 |
| --- | --- | --- | --- | --- |
| [FibonacciPrimes · 研究报告](attempts/FibonacciPrimes/REPORT.md) | 初等数论 | **Partial** | 下标 0 到 4723 恰有 23 个素数项，最后一项有 987 位。此外只有一项是素数的高次幂，即 $F_6=8$。奇数下标不超过 14000 时，唯一的立方数值是 1。素数项的无限性仍待证明。 | [Gacha.lean](attempts/FibonacciPrimes/Gacha.lean) |

## 无界下标上的结果

以下结论在 Lean 中成立。$P^-(m)$ 表示 $m$ 的最小素因子，$\pi(x)$ 表示不超过 $x$ 的素数个数。

- 对所有充分大的 $X$，超过 90% 的素数 $p\le X$ 满足 $P^-(F_p)>2^{-30}p\log p$。每个充分大的区间 $(N,2N]$ 中，超过 $\pi(2N)/10$ 个素数下标满足 $P^-(F_p)>2^{-31}p\log p$。
- 若 $K(p)=o(\log p)$，满足 $P^-(F_p)>pK(p)$ 的素数下标在全体素数中的相对密度为 1。在每个倍长区间 $(N,2N]$ 的素数中，满足同一条件的比例也随 $N$ 趋于 1。
- 对每个素数 $p>5$，$F_p$ 为素数当且仅当 $3\Lambda(F_p)>\log F_p$，其中 $\Lambda$ 是 von Mangoldt 函数。对每个合数下标 $n>6$，$F_n$ 至少有两个不同的素因子。

## 复现本轮

在仓库根目录运行以下命令。Lean 使用锁定的 4.33.1 工具链，Python 脚本只使用标准库。

```sh
lake exe cache get
lake build
python scripts/audit.py
python attempts/FibonacciPrimes/experiment.py
python attempts/FibonacciPrimes/linear_experiment.py
python attempts/FibonacciPrimes/kummer_pair_experiment.py
python attempts/FibonacciPrimes/boundary_experiment.py
python attempts/FibonacciPrimes/dickson_experiment.py
python attempts/FibonacciPrimes/polynomial_gcd_experiment.py
python attempts/FibonacciPrimes/four_experiment.py
python attempts/FibonacciPrimes/six_experiment.py
python attempts/FibonacciPrimes/primary_experiment.py
python attempts/FibonacciPrimes/large_factor_experiment.py
python attempts/FibonacciPrimes/effective_experiment.py
python attempts/FibonacciPrimes/lucas_certificates.py
python attempts/FibonacciPrimes/check_fib_lucas.py
python attempts/FibonacciPrimes/check_fib2971.py
python attempts/FibonacciPrimes/check_prefix2971.py
python attempts/FibonacciPrimes/check_fib4723_trace.py
python attempts/FibonacciPrimes/check_prefix4722.py
python attempts/FibonacciPrimes/check_prime_power_census.py
python -B attempts/FibonacciPrimes/least_factor_mass_windows.py
python attempts/FibonacciPrimes/gaussian_cube_thue.py
python attempts/FibonacciPrimes/thue_gap_certificates.py
python attempts/FibonacciPrimes/rank_order_experiment.py
python attempts/FibonacciPrimes/log_slope_experiment.py
python scripts/draw.py --receipt d1
```

审计逐项打印定理的公理依赖。核对原题时，另取一份含固定提交的猜想池克隆。

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
python scripts/check_statement.py ../formal-conjectures attempts/FibonacciPrimes
```

原题来自 The Formal Conjectures Authors。原始命题及其出处见[固定版本源码](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/FibonacciPrimes.lean#L28-L38)。代码采用 [Apache License 2.0](LICENSE)。
