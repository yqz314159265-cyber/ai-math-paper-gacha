# AI Math Paper Gacha · 数学论文抽卡

> **AI-Generated Math Gacha Disclaimer**
>
> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-27 首抽，2026-11-29 启动多题研究。各原题的验证状态见下表。

## 研究框架与复现

从锁定的 Formal Conjectures 版本抽取开放声明，按三题候选清单随机选定新题。每个研究轮给 FibonacciPrimes 固定一个旗舰席，其余主线席继续检验可计算的 T1/T2 卡。原题、数学障碍、计算脚本和证明保存在各题目录；轻量主档指向完整的历史归档。[调度规范](methodology/SPEC.md) · [当前档案](state/PORTFOLIO.json) · [实际研究轮](state/RESEARCH_ROUNDS.json)

候选结论先经过 Lean 构建、固定题干核对和全量公理审计，再交给未参加解题的审稿代理。审稿人检查原文、证明非退化性、在先结果和内核复现，任一项可否决入账。表内分别给出数学状态与原创性分级。读者可以从每张题卡的 **Adversarial Review** 追到原始出处和审稿意见。[派工记录](state/referee-dispatch/run-ledger.json) · [体制演进](methodology/EVOLUTION_LOG.md)

在带有锁定上游提交的 checkout 下，执行 `lake exe cache get`、`lake build`，再运行 `python engine/audit.py --upstream <本地上游目录> --manifest engine/claims.json` 可重放声明锁与公理检查。`python -m unittest discover -s engine/tests` 检验调度、存储和审稿门禁。[固定工具链](lean-toolchain) · [公理原始输出](state/audits/)

在收到独立审稿意见后，运行 `python engine/referee_gate.py --root . --verify-closures --verify-publication` 可以逐题核对通过、否决及报告中的公开等级。指定上游 checkout 时设置 `GACHA_UPSTREAM`。每个已归档结果均有原始出处、署名审稿意见和相应内核收据。[独立审稿规范与命令](methodology/SPEC.md)

## 抽卡记录

<!-- portfolio:begin -->

框架 V1.2 · 抽签规则 V1.1 · 调度记录 96 · 研究并发上限 6 · 难题席位上限 2，其中一个是 FibonacciPrimes 常驻席。

| 题目 | 方向 | 已证结论与证据范围 | Lean 文件 | 分档 | 状态 | 原创性分级 | 负责人 | 下一动作 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [OEIS-A189409](attempts/OEIS-A189409/REPORT.md) | 复核前九个素数乘积平方加一的平方因子反例 | n=9 时有平方因子 29²。2026 年 8 月 OEIS Open 已有同一反例及通过 SafeVerify 的形式化；本仓库核验同一数学事实。 | [PrimorialSprint.lean](attempts/OEIS-A189409/PrimorialSprint.lean) | T1 | Disproved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [244c113e867cb557efe9](attempts/244c113e867cb557efe9/REPORT.md) | OEIS A212334 · 素数指标的五次幂同余 | 独立复审通过。移植 Clary、Jetski 已公开的 Lean 证明，覆盖所有素数 p≥5；另有公开的逐项初等证明。 | [A212334ClaryPort.lean](attempts/244c113e867cb557efe9/A212334ClaryPort.lean)<br>[A212334Source.lean](attempts/244c113e867cb557efe9/A212334Source.lean) | T1 | Solved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [97f243d22d72e5cc086e](attempts/97f243d22d72e5cc086e/REPORT.md) | A002326 · 模素数幂的乘法阶 | 在 100 万以内复核 78,497 个奇素数。Lean 核验两个已知二阶例外在更高一阶的确切商余数 487、51，并证明除数指数到费马指数的赋值保持。 | [A002326Source.lean](attempts/97f243d22d72e5cc086e/A002326Source.lean)<br>[WieferichFinite.lean](attempts/97f243d22d72e5cc086e/WieferichFinite.lean)<br>[A002326ValuationCompare.lean](attempts/97f243d22d72e5cc086e/A002326ValuationCompare.lean) | T1 | Partial | — | sprint-next | 把三个实际乘法阶接上赋值比较，验证原题与不存在三阶例外的等价式。 |
| [494e9b866bc6c96a405c](attempts/494e9b866bc6c96a405c/REPORT.md) | OEIS A331631 · 贪心三倍数列 | 复核 Chris Wiseman 的公开证明：每段有最小停止指数，贪心拼接无重复并遍历所有正整数。 | [A331631Permutation.lean](attempts/494e9b866bc6c96a405c/A331631Permutation.lean)<br>[A331631DigitsPowers.lean](attempts/494e9b866bc6c96a405c/A331631DigitsPowers.lean)<br>[A331631GreedyBlock.lean](attempts/494e9b866bc6c96a405c/A331631GreedyBlock.lean) | T1 | Solved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [37a1b9c8c936bbb897e5](attempts/37a1b9c8c936bbb897e5/REPORT.md) | OEIS A005258 · Apéry 多项式不可约性 | 任意素数 p 与 r≥0，指标 (p−1)pʳ 的多项式不可约。其中 2·3^(4t+3) 给出无穷多个超出 2 的幂和素数减一两类的指标。一般指标仍待证。 | [AperyStrictExtension.lean](attempts/37a1b9c8c936bbb897e5/AperyStrictExtension.lean)<br>[AperyScaledFamily.lean](attempts/37a1b9c8c936bbb897e5/AperyScaledFamily.lean)<br>[AperyFamilies.lean](attempts/37a1b9c8c936bbb897e5/AperyFamilies.lean)<br>[AperyUnbounded.lean](attempts/37a1b9c8c936bbb897e5/AperyUnbounded.lean)<br>[AperyCoeff.lean](attempts/37a1b9c8c936bbb897e5/AperyCoeff.lean)<br>[PrimePowerCentralBinom.lean](attempts/37a1b9c8c936bbb897e5/PrimePowerCentralBinom.lean)<br>[RabinSufficiency.lean](attempts/37a1b9c8c936bbb897e5/RabinSufficiency.lean) | T1 | Partial | — | sprint-prefix | 完成同一工作树的全公理审计；研究未平移 Eisenstein 的数位必要条件及奇素数幂的平移路线。 |
| [OeisA86766_conjecture2](attempts/OeisA86766_conjecture2/REPORT.md) | OEIS A086766 · 十进制连写后的素性 | OEIS 已记录猜想为假。本仓库以 104040 为见证，对每个正连写次数给出合数证书，并形式化一个反例族。 | [OEISA086766Counterexample.lean](attempts/OeisA86766_conjecture2/OEISA086766Counterexample.lean)<br>[OEISA086766Family.lean](attempts/OeisA86766_conjecture2/OEISA086766Family.lean)<br>[OEISA086766RepeatClosure.lean](attempts/OeisA86766_conjecture2/OEISA086766RepeatClosure.lean) | T1 | Disproved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [68cf84526905ad777f93](attempts/68cf84526905ad777f93/REPORT.md) | OEIS A092243 · 相邻素数间隙的累计得分 | 复核已知见证 n=261150，得分恰为 1。主证明复用 Chris Wiseman 的位掩码证书，另有 n=500000 得分恰为 517 的证书。 | [PrimeGapFirstScore.lean](attempts/68cf84526905ad777f93/PrimeGapFirstScore.lean)<br>[PrimeGapSecondScore.lean](attempts/68cf84526905ad777f93/PrimeGapSecondScore.lean)<br>[PrimeGapTug.lean](attempts/68cf84526905ad777f93/PrimeGapTug.lean)<br>[PrimeGapBitmask.lean](attempts/68cf84526905ad777f93/PrimeGapBitmask.lean)<br>[PrimeGapExact.lean](attempts/68cf84526905ad777f93/PrimeGapExact.lean) | T1 | Solved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [39209ab27a2020066ae2](attempts/39209ab27a2020066ae2/REPORT.md) | Rudin 平方项问题 · 公差唯一性 | 题干扩大了论文的唯一性范围。N=6、7 时公差 120 的构造推翻卡池字面断言，Rudin 原猜想仍开放。 | [RudinLiteralRefutation.lean](attempts/39209ab27a2020066ae2/RudinLiteralRefutation.lean)<br>[RudinSevenPointwise.lean](attempts/39209ab27a2020066ae2/RudinSevenPointwise.lean) | T1 | Statement-Bug | Statement-Bug | 已归档 | 修正题意或形式化差异后，重新提交独立复审。 |
| [Wikipedia_CarmichaelTotient](attempts/Wikipedia_CarmichaelTotient/REPORT.md) | 构造欧拉函数相同值的不同原像 | Lean 证明任一正反例必须被 2²·3²·7²·43² = 3261636 整除，复核经典必要条件。原题仍未解决。 | [CarmichaelSprint.lean](attempts/Wikipedia_CarmichaelTotient/CarmichaelSprint.lean) | T2 | Partial | — | 待分配 | Inspect the last tactic goals and supply a constructive witness or a structural reduction. |
| [Erdos1056](attempts/Erdos1056/REPORT.md) | 阶乘模素数的重复余数与连续区间乘积 | Lean 证明阶乘余数判据，核验了四个及六个区间的完整见证。Python 复核了 Andersen 的 14 个区间和模数 10428007；任意多个区间的结论待证。 | [Erdos1056Sprint.lean](attempts/Erdos1056/Erdos1056Sprint.lean) | T2 | Partial | — | 待分配 | 用余数桶检验 k=14 见证能否进一步延伸；同时保留任意 k 的对数规模障碍。 |
| [9c22c8b182b0ad441f84](attempts/9c22c8b182b0ad441f84/REPORT.md) | Erdős 670 · 欧氏空间中的分离距离 | 正在固定版本上复核 John Tripodo 的 29 维反例，已重建距离谓词依赖。 | 尚未登记 Lean 文件 | T2 | Partial | — | sprint-envelope | 分段重编译几何分离引理后，检查最终否定命题及授权来源。 |
| [VCDimConvex_two_two_R3](attempts/VCDimConvex_two_two_R3/REPORT.md) | 三维凸集的加法 VC₂ 维数上界 | 移植 n1ghtr1der365 的公开 Lean 证明，覆盖三维中所有凸集并处理退化网格，得到加法 VC₂ 维数至多 2。 | [VCDimConvexR3.lean](attempts/VCDimConvex_two_two_R3/VCDimConvexR3.lean) | T2 | Solved | Known-Formalized | 已归档 | 独立复审和内核收据均通过；保留审稿档案及可复核证据。 |
| [WOWII-133](attempts/WOWII-133/REPORT.md) | 检验图论猜想 133 的定义差异及测地路径路线 | 测地线给出路径顶点数 ≥ 半径＋1，Lean 已据此证明含四边形的整个分支。无四边形分支仍开放；Petersen 图的精确计算达到等号。 | [WOW133Sprint.lean](attempts/WOWII-133/WOW133Sprint.lean)<br>[WOW133Paths.lean](attempts/WOWII-133/WOW133Paths.lean) | T2 | Partial | — | 待分配 | 对树证明局部独立数均值等于 2−2/n，并将中心点的半径与直径路径长度联系起来。 |
| [a1f54bc5df4216b404b3](attempts/a1f54bc5df4216b404b3/REPORT.md) | Erdős 问题 1189：不可约覆盖系倒数和的增长 | Lean 核验模 12、五个模数的有限覆盖证书及倒数和至少 4/3；该模块未形式化其与上游原谓词的翻译，也未证明渐近结论。 | [N12Check.lean](attempts/a1f54bc5df4216b404b3/N12Check.lean) | T3 | Partial | — | 待分配 | 将这五个排除定理与上游 IsIrreducibleCoveringSet 对接；保持未知答案函数不变。 |
| [c8e810438bfaa593c8a1](attempts/c8e810438bfaa593c8a1/REPORT.md) | OEIS A242174 · Franel 数的新素因子 | 在原题范围内核准 45 对参数，唯一例外为 (5,4)。二阶边界在 n≥2 有新素因子恰当且仅当 2n−1 为素数，失败指标无界。原题要求 r>2。 | [FranelOrderTwo.lean](attempts/c8e810438bfaa593c8a1/FranelOrderTwo.lean)<br>[FranelSmallOrders.lean](attempts/c8e810438bfaa593c8a1/FranelSmallOrders.lean)<br>[FranelSource.lean](attempts/c8e810438bfaa593c8a1/FranelSource.lean)<br>[FranelBoundary.lean](attempts/c8e810438bfaa593c8a1/FranelBoundary.lean)<br>[FranelFiniteClassification.lean](attempts/c8e810438bfaa593c8a1/FranelFiniteClassification.lean) | T3 | Partial | — | 待分配 | 寻找 r≥3 的无穷指标新素因子构造或用整除序列建立缺失的统一阈值。 |
| [3f5c3194181143d180b1](attempts/3f5c3194181143d180b1/REPORT.md) | 椭圆曲线 · 有理数上的秩无界性 | 数学评估调至 T4。按高度枚举约化方程，研究任意高秩见证越过高度界的必要条件。 | 尚未登记 Lean 文件 | T4 | Partial | — | sprint-limits | Compare the pinned original to published mathematics, run an exact Python search and construct a first formal theorem. |
| [35cc391c4f5efc2b5ade](attempts/35cc391c4f5efc2b5ade/REPORT.md) | Erdős 1174(i) · 可数边着色与单色三角形 | Lean 证明任何见证图的顶点数都严格大于连续统。首个不同位着色排除了所有较小图；仍缺无四阶团的正面构造。 | [Erdos1174CardinalObstruction.lean](attempts/35cc391c4f5efc2b5ade/Erdos1174CardinalObstruction.lean) | T4 | Partial | — | 待分配 | 检验最小可能基数上的构造，在已知相对一致性边界内寻找可由原公理证明的中间命题。 |
| [57029e2bc24b1e0b40db](attempts/57029e2bc24b1e0b40db/REPORT.md) | Erdős 739 · GCH 与无限图的子图色数 | 固定原题要求 GCH 及所有无限基数对。已核对 Komjáth 反模型的基数算术；正例从包含指定基数团的图入手。 | 尚未登记 Lean 文件 | T4 | Partial | — | 待分配 | 在共享内核队列复核可数目标子图定理，完整 GCH 命题保留在难题池。 |
| [851fab76d710768d7849](attempts/851fab76d710768d7849/REPORT.md) | Erdős 951 · Beurling 广义素数的刚性 | 对值为 2 和 4 的生成元，证明有限指数向量集的两种平移可产生恰好双倍的不同向量，并控制其乘积值。一般渐近刚性仍开放。 | [BeurlingCollision.lean](attempts/851fab76d710768d7849/BeurlingCollision.lean) | T4 | Partial | — | 待分配 | 将排除额外生成元的有限集结论连接到全体小于 X 的指数向量，并处理一般 o(log x) 假设。 |
| [FibonacciPrimes](attempts/FibonacciPrimes/REPORT.md) | 旗舰常驻席 · 斐波那契素数 | 设 ε=(5/p)。对素数 p>5，Lean 证明 F_(p−ε)/p 模 p 等于其邻项 Fₚ 完整素因子分解的带符号乘数和的两倍，并得到平方整除的双向判据。无限性仍待证。 | [FibonacciCassiniWeightedQuotient.lean](attempts/FibonacciPrimes/Gacha/FibonacciCassiniWeightedQuotient.lean)<br>[FibonacciFlagshipWeightedFactors.lean](attempts/FibonacciPrimes/Gacha/FibonacciFlagshipWeightedFactors.lean)<br>[PrimeIndexCassiniQuotient.lean](attempts/FibonacciPrimes/Gacha/PrimeIndexCassiniQuotient.lean) | T4 | Partial | — | moonshot-parity | 按已开启的第三轮基线推导模 p³ 的 Cassini 二次修正，以可复算的非零边界样例检验其信息量。 |
| [8398d9403180c804510f](attempts/8398d9403180c804510f/REPORT.md) | Green 68 · 射影平面阻塞集 | 已证 p<1000 的整平面构造，以及逐线排除两种坏染色、得到阻塞集的计数条件。 | [BadLineCount.lean](attempts/8398d9403180c804510f/BadLineCount.lean)<br>[ProjectiveBlocking.lean](attempts/8398d9403180c804510f/ProjectiveBlocking.lean)<br>[LineCount.lean](attempts/8398d9403180c804510f/LineCount.lean)<br>[FiniteColoring.lean](attempts/8398d9403180c804510f/FiniteColoring.lean) | T4 | Partial | — | 待分配 | 在有限着色样本空间形式化空线与过密线的计数，再与射影平面的线数和每线点数连接。 |
| [dafc703f727a0e3db5de](attempts/dafc703f727a0e3db5de/REPORT.md) | OEIS A051903 · 欧拉函数与质因子的最大指数 | 形式化上游所述的完整 Lehmer 归约，逐点证明两种整除条件等价。是否存在合数见证仍开放。 | [PrimeExponentReduction.lean](attempts/dafc703f727a0e3db5de/PrimeExponentReduction.lean)<br>[TotientExponentBridge.lean](attempts/dafc703f727a0e3db5de/TotientExponentBridge.lean)<br>[LehmerEquivalence.lean](attempts/dafc703f727a0e3db5de/LehmerEquivalence.lean) | T4 | Partial | — | 待分配 | 在无平方因子且 φ(n) 整除 n−1 的剩余分支，研究不同素因子的联合同余约束。 |
| [b68352c946b997a1ffa3](attempts/b68352c946b997a1ffa3/REPORT.md) | Pierpont 素数 · 指数约化及有限分类 | 除素数 2，指数的最大公因数必为 2 的幂；在 0≤a,b≤20 的 441 对中，Lucas 证书和真因子给出 77 个素数、364 个合数。无穷性开放。 | [PierpontFiniteClassification.lean](attempts/b68352c946b997a1ffa3/PierpontFiniteClassification.lean)<br>[PierpontLucasCertificate.lean](attempts/b68352c946b997a1ffa3/PierpontLucasCertificate.lean)<br>[PierpontExponentObstruction.lean](attempts/b68352c946b997a1ffa3/PierpontExponentObstruction.lean) | T4 | Partial | — | 待分配 | 对 (a,b) 同有大于一的奇因子时的复合分解进行机械核证，随后给出可复算的筛选计数。 |

<!-- portfolio:end -->

每个研究轮为斐波那契素数保留一个常驻创新席。该轮须交付新的 Lean 定理和公理输出，其他席位并行研究 T1/T2。实际轮次与证据见[研究轮登记](state/RESEARCH_ROUNDS.json)。完整研究状态、分工和重放流程见[在研档案](state/PORTFOLIO.json)、[候选队列](state/QUEUE.json)、[调度规范](methodology/SPEC.md)与[实测演进记录](methodology/EVOLUTION_LOG.md)。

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
