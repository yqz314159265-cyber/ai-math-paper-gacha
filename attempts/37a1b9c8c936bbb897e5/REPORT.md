# A005258 · Apéry 多项式的有理不可约性

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

孙智伟在 2013 年提出：对每个正整数 n，有理系数多项式
$$P_n(X)=\sum_{k=0}^n\binom nk^2\binom{n+k}k X^k$$
是否不可约？最后一个二项式系数只取一次。固定卡池将这项猜想列为开放问题。[OEIS A005258](https://oeis.org/A005258) · [固定 Lean 原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/5258.lean)

```lean
theorem conjecture (n : ℕ) (hn : 1 ≤ n) : Irreducible (aperyPoly n)
```

第 57 轮随机抽签的三项为 OeisA5258.conjecture、Erdos1020.erdos_1020、HardyLittlewood.second_hardy_littlewood_conjecture，抽中第一项。

对任意素数 $p$ 和任意自然数 $r$，Lean 已证明 $P_{p-1}$ 和 $P_{2^r}$ 在有理数域上不可约。因此已证指标构成无限集。对其余指标，原问题仍开放。

## 全部素数方向的缩放

对任意素数 p 和 r≥0，令 n=(p−1)pʳ，原有理多项式 Pₙ 在 ℚ 上不可约。Lucas 数位同余把内部系数的 p 整除性从 n 传到 pn。对中央二项系数，阶乘的赋值式给出 vₚ(C(2pn,pn))=vₚ(C(2n,n))。初始指标 p−1 的赋值恰为 1，故缩放后的每一步仍满足倒数多项式的 Eisenstein 判据。n=20 就给出超出先前两族的一项：20 不是二的幂，而 21 为合数。[主定理](AperyScaledFamily.lean) · [中央系数赋值](AperyScaledCentral.lean) · [内部系数](AperyScaledCoefficients.lean)

独立分模块构建 `lake build AperyScaledFamily` 已通过。对完整工作树的公理输出另随本次公开存档登记。

## 有限域不可约证书的充分性

对有限域上的首一多项式，已把 Rabin 判据的整除条件和互素条件接到不可约性。该结果提供新的证书验证入口；当前公开的 Apéry 无限指标族仍由 Eisenstein 路线给出。[判据](RabinSufficiency.lean) · [逐项内核公理输出](../../state/audits/2026-11-29-native-inventory.txt)

## 已编译的二项式同余

令 p 为素数，m=pʳ，r 可以为零。Vandermonde 恒等式把中央二项式系数 C(2m,m) 写成一整行二项式系数的平方和。两个端点各贡献 1；其余的 C(m,k) 都被 p 整除，所以整行平方和模 p² 等于 2。Lean 已单独核验该同余，并验证整数多项式升到有理数域后恰等于原题中的多项式。[同余证明](PrimePowerCentralBinom.lean) · [系数与原题](AperyCoeff.lean)

整库验证覆盖 263 个 Lean 文件和 1,675 项公理报告，包含本题固定命题的类型锁。[原始检查记录](../../state/audits/2026-11-29-greedy-permutation.txt)

## 两个无穷指标族

令 $R_n(X)=X^n P_n(1/X)$。由于 $P_n(0)=1$，$R_n$ 是首一整系数多项式，常数项为 $C(2n,n)$。若一个素数整除所有非首项系数，而其平方不整除常数项，艾森斯坦判别法给出 $R_n$ 的不可约性。系数反转和高斯引理把这个结论传回有理数域上的 $P_n$。[反转与高斯引理](AperyMirrorBridge.lean) · [针对原多项式的判别法](AperyEisensteinCriterion.lean)

* 当 $n=p-1$ 时，$1≤k<p$ 保证 $p$ 整除 $C(p-1+k,k)$。中央二项式系数 $C(2p-2,p-1)$ 的 $p$ 进赋值为 1，因为将两个 $p-1$ 按 $p$ 进制相加恰好发生一次进位。这包含 $p=2$。[整除性与赋值](A005258PrimeMinusOne.lean)
* 当 $n=2^r$ 时，恒等式 $C(n+k,2k)C(2k,k)=C(n+k,k)C(n,k)$ 与 $C(2k,k)$ 在 $k>0$ 时为偶数，推出任意 $P_n$ 的正次项系数都为偶数。令 $n=2^r$，则 $C(2n,n)$ 的 2 进赋值恰为 1。这包含 $r=0$。[奇偶性和中央系数](AperyPowerTwoCoefficients.lean)

两个结果都直接陈述为原题有理多项式的不可约性。取 $n=2^M$ 即可在任意界 $M$ 以上取得一个已证指标。[两个子族的 Lean 定理](AperyFamilies.lean) · [无限性](AperyUnbounded.lean)

## 计算与其他路线

Python 对 $1≤n≤128$ 检查了中间系数的奇偶性，以及首项系数的 2 进赋值等于 $n$ 的二进制位中 1 的个数。SymPy 1.14.0 精确分解了 $1≤n≤30$ 的全部多项式，得到的每个因子表都只有一个次数为 $n$ 的因子。[复算脚本](probe.py)

第三条路线在奇素数幂指标上平移倒数多项式。Lean 已证明：若奇素数 $p$ 满足 $p^2$ 不整除 $2^p-2$，那么任意 $r≥1$ 也有 $p^2$ 不整除 $2^{p^r}-2$。把这个模平方结论与平移后的常数项对接，才能得到新的不可约性子族。[模平方的指数周期](PrimeSquareExponentPeriod.lean)

整库构建及公理检查通过。本轮核对 14 份原题锁、274 个 Lean 文件，取得 1,728 项公理输出。[完整验证记录](../../state/audits/2026-11-29-rudin-apery.txt)

```text
'AperyFamilies.aperyPoly_irreducible_primeMinusOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'AperyFamilies.aperyPoly_irreducible_twoPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'AperyFamilies.infinitely_many_irreducible_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

上一轮全库核验结果为 `Audit passed: lake build; 15 source claims; 5178 axiom reports; 292 Lean files scanned; 5149 module-owned theorem constants inventoried.`。[完整公理输出](../../state/audits/2026-11-29-flagship-round1.txt)

### 第二轮 T1 计算证书

在 2≤n≤80 中剔除此前研究的指标族及单独处理的 n=14，得到 27 个候选。对于 n=24，倒数多项式代入 X−2 后模 23 等于 X²⁴，常数项为 −216074917300069492964，模 23² 余 115。n=15 则有模 37 的 Rabin 证书。完整输出列出余式、两个最大公因式和额外枚举的平移范围。这些计算已用 Python 复算；本段两个指标的 Lean 证书仍待核验。[复算程序](small_prime_witness_search.py) · [确定性输出](small-prime-witnesses.txt)

### 明确避开旧子族的已编译序列

新增 `AperyStrictExtension.lean` 定义 `index(t)=2·3^(4t+3)`，并调用已证明的缩放族定理，得到每个 `t≥0` 的 `P_index(t)` 在有理数域上不可约。该序列严格递增；每项被 3 整除，故不是 2 的幂；每项加 1 被 5 整除且大于 5，故其后继不是素数，也就不是“素数减一”指标。它给出一个明确的无限序列，位于本报告先前展示的两个子族之外；其余正指标仍待处理。

本轮全库构建通过，核对 17 个源声明，扫描 297 个 Lean 文件，盘点 5,221 个定理常量并取得 5,253 项公理输出。[内核逐项输出](../../state/audits/2026-11-29-post-review-draw.txt)

## 素数加一指标的平移判据

设 $R$ 为指标 $p+1$ 的整数倒数多项式。对素数 $p≥5$，Lean 的单模块检查已验证以下充分条件：若 $R(X-2)≡X^{p+1}$ 模 $p$，而且 $R(-2)≡-18p$ 模 $p^2$，则原有理多项式不可约。第二个条件使常数项恰被 $p$ 整除一次。前两个同余由两条独立的通用证明路线继续攻坚。整数计算已直接复核 $5≤p≤997$ 的全部 166 个素数。$p=2,3$ 时常数项均被 $p^2$ 整除。[充分条件](AperySuccessorCriterion.lean) · [直接计算](successor_probe.py) · [实验数据](successor-results.json)

该批次的全库构建核对了 18 项锁定声明和 307 个 Lean 文件，清点 5,362 个模块所属定理常量，取得 5,395 项公理输出。[本次逐项内核记录](../../state/audits/2026-11-29-a212334-candidate.txt)
