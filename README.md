# AI Math Paper Gacha · 数学论文抽卡

> **AI-Generated Math Gacha Disclaimer**
>
> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-27 首抽，2026-11-29 启动多题研究。各原题的验证状态见下表。

## 抽卡记录

<!-- portfolio:begin -->

V1 · 调度记录 31 · 研究并发上限 6 · 难题席位上限 2。

| 题目 | 方向 | 已证结论与证据范围 | Lean 文件 | 分档 | 状态 | 负责人 | 下一动作 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [OEIS-A189409](attempts/OEIS-A189409/REPORT.md) | 复核前九个素数乘积平方加一的平方因子反例 | Lean 全库审计通过：238 个 Lean 文件、1,445 项公理报告；核验完整原题的否定及 n=9 时 29² 整除该项。反例由公开来源先行提出，本项目重建并复核证书。 | [PrimorialSprint.lean](attempts/OEIS-A189409/PrimorialSprint.lean) | T1 | Disproved | 待分配 | 已归档，保留内核审计收据。 |
| [OeisA86766_conjecture2](attempts/OeisA86766_conjecture2/REPORT.md) | 复核 n=104040 的十进制连写数列反例 | 公开来源先行给出反例。报告给出针对所有重复次数的因式分解论证，Python 已复核前 300 项；该全称论证及对原题的否定尚无 Lean 证书。 | 尚未登记 Lean 文件 | T1 | Partial | sprint-prefix | 从连写十进制串推出两个对任何长度均大于一的整数因子，并对照上游 a 的定义。 |
| [Wikipedia_CarmichaelTotient](attempts/Wikipedia_CarmichaelTotient/REPORT.md) | 构造欧拉函数相同值的不同原像 | Lean 证明任何正整数反例都必须是 36 的倍数；Python 精确检验至 100000 的显式配对构造。尚未排除所有 36 的倍数，原题未解决。 | [CarmichaelSprint.lean](attempts/Wikipedia_CarmichaelTotient/CarmichaelSprint.lean) | T2 | Partial | 待分配 | Inspect the last tactic goals and supply a constructive witness or a structural reduction. |
| [Erdos1056](attempts/Erdos1056/REPORT.md) | 阶乘模素数的重复余数与连续区间乘积 | Lean 证明区间乘积同余的阶乘余数判据，并核验 p=17、k=4 的见证；Python 另检出 p=71、k=6。报告未重放公开的 k=14 例子，原题未解决。 | [Erdos1056Sprint.lean](attempts/Erdos1056/Erdos1056Sprint.lean) | T2 | Partial | 待分配 | 用余数桶检验 k=14 见证能否进一步延伸；同时保留任意 k 的对数规模障碍。 |
| [VCDimConvex_two_two_R3](attempts/VCDimConvex_two_two_R3/REPORT.md) | 三维凸集的加法 VC₂ 维数上界 | Lean 全库审计通过：238 个 Lean 文件、1,445 项公理报告；重放了乘法定义经 to_additive 生成的加法定义，并核验原题完整类型与 (2,2) 上界。数学证明归于公开的 n1ghtr1der365 仓库；上游题库目标仍标 sorry。 | [VCDimConvexR3.lean](attempts/VCDimConvex_two_two_R3/VCDimConvexR3.lean) | T2 | Solved | 待分配 | 已归档，保留内核审计收据。 |
| [WOWII-133](attempts/WOWII-133/REPORT.md) | 检验图论猜想 133 的定义差异及测地路径路线 | Python 精确枚举所有 2–7 阶连通标号图，未发现反例；Lean 证明了测地线子段与弦的辅助事实。列表层面的诱导路径引理和一般猜想尚未证明。 | [WOW133Sprint.lean](attempts/WOWII-133/WOW133Sprint.lean) | T2 | Partial | sprint-limits | 验证测地支撑列表，求无四边形图两个不等式版本的精确裕量。 |
| [a1f54bc5df4216b404b3](attempts/a1f54bc5df4216b404b3/REPORT.md) | Erdős 问题 1189：不可约覆盖系倒数和的增长 | Lean 核验模 12、五个模数的有限覆盖证书及倒数和至少 4/3；该模块未形式化其与上游原谓词的翻译，也未证明渐近结论。 | [N12Check.lean](attempts/a1f54bc5df4216b404b3/N12Check.lean) | T3 | Partial | 待分配 | 将这五个排除定理与上游 IsIrreducibleCoveringSet 对接；保持未知答案函数不变。 |
| [FibonacciPrimes](attempts/FibonacciPrimes/REPORT.md) | 用素数指标的因子同余与加权筛研究斐波那契素数 | Lean 证明有限筛避开固定因子、素因子的允许剩余类，以及若干增长筛界和计数结论；这些部分结果不证明 F_p 为素数，原题无限性仍未解决。 | [Reduction.lean](attempts/FibonacciPrimes/Gacha/Reduction.lean)<br>[ActivePrimeIndexEscape.lean](attempts/FibonacciPrimes/Gacha/ActivePrimeIndexEscape.lean)<br>[WeightedSieve.lean](attempts/FibonacciPrimes/Gacha/WeightedSieve.lean) | T4 | Partial | moonshot-parity | 在独立文件核验四个候选边界及筛权乘积，再进入全量审计。 |

<!-- portfolio:end -->

侦察员检索固定版本的开放声明，主线代理寻找可验证的证明和反例，难题代理保留一个斐波那契研究席位。完整研究状态、分工和重放流程见[在研档案](state/PORTFOLIO.json)、[候选队列](state/QUEUE.json)、[调度规范](methodology/SPEC.md)与[实测演进记录](methodology/EVOLUTION_LOG.md)。

## 首抽的已验结果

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
python engine/audit.py --upstream ../formal-conjectures --manifest engine/claims.json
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
