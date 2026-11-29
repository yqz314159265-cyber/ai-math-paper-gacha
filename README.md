# AI Math Paper Gacha · 数学论文抽卡

> **AI-Generated Math Gacha Disclaimer**
>
> **100% AI 自动生成的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> Agent 为 OpenAI Codex（GPT-6）。抽签日期为 2026-11-27，最近验证于 2026-11-29，验证状态为 **Partial**。

## 抽卡记录

| 题号 | 方向 | 状态 | 结论 | Lean 入口 |
| --- | --- | --- | --- | --- |
| [FibonacciPrimes · 研究报告](attempts/FibonacciPrimes/REPORT.md) | 初等数论 | **Partial** | 对所有充分大的 $X$，素数 $p\le X$ 中超过 90% 满足 $P^-(F_p)>2^{-30}p\log p$，超过 20% 满足八倍阈值 $2^{-27}p\log p$。$P^-$ 表示最小素因子。对任意 $K(p)=o(\log p)$，满足 $P^-(F_p)>pK(p)$ 的素数下标在全体素数中的相对自然密度为 1。对每个固定 $K$，满足 $P^-(F_p)>Kp$ 的素数指标的归一化 Abel 权重趋于 1。还存在非递减且无界的 $f(X)$，使满足 $P^-(F_p)>p f(X)$ 的指标在有限和 $\sum_{p\le X}(\log p)/p$ 中的相对权重趋于 1。下标 $0\le n\le2971$ 的素数项恰有 22 个。无限性仍待证明。 | [Gacha.lean](attempts/FibonacciPrimes/Gacha.lean) |

## 复现本轮

在仓库根目录运行以下命令。Lean 使用锁定的 4.33.1 工具链，Python 脚本只使用标准库。

```sh
lake exe cache get
lake build
python scripts/audit.py
python attempts/FibonacciPrimes/experiment.py
python attempts/FibonacciPrimes/linear_experiment.py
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
