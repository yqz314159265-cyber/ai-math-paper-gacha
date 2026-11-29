# A086766 第二猜想 · 十进制连写素数

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Disproved**

Farideh Firoozbakht 问，对于不能写成十的幂的正整数 $n$，是否总能把它重复连写若干次，再在末尾追加数字 1，得到素数。固定原题是 `theorem conjecture2 (n : ℕ) (hn : 0 < n) (h : ∀ m : ℕ, n ≠ 10 ^ m) : a n ≠ 0`。函数 `a` 取满足条件的正重复次数的下确界。上游在 2026-11-28 已公布反例，本仓研究的是在锁定工具链上的复现。[原始声明](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/86766.lean#L158-L164) · [公开反例与出处](https://github.com/google-deepmind/formal-conjectures/pull/8408)

取 $n=104040$。它是 3 的倍数，十的幂都与 3 互素。把 $n$ 重复连写 $r$ 次再追加 1，所得 $p_r$ 满足

$$999999p_r=(1020\cdot10^{3r}-201)(1020\cdot10^{3r}+201).$$

对正整数 $r$，令 $u=10^{3(r-1)}$。几何和的末项给出 $p_r\ge1040400u^2+1$，大于较大的因子 $1020000u+201$，而较小的因子也为正。如果 $p_r$ 为素数，它必须整除其中一个因子，和这两个严格界矛盾。按这条路线只需复核一个几何和恒等式和两个大小关系，即可处理无穷多个重复次数。

用 `python attempts/OeisA86766_conjecture2/verify.py` 重放前 300 个重复次数的整数检查。全称证明、空集的下确界以及对原题的否定均已通过 Lean 4.33.1 整仓构建。审计器逐项比对了三个原始参数、结论及上游序列定义。本轮共核对 242 个 Lean 文件、6 份原题锁和 1,483 项公理报告。[证明文件](OEISA086766Counterexample.lean) · [完整审计记录](../../state/audits/2026-11-29-serial-numbers.txt)

```text
'OeisA86766Counterexample.conjecture2_universal_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 一族带有显式真因子的反例

对任意整数 $j\ge1$，取 $S_j=\sum_{0\le i<j}100^i$，令 $n_j=10(101S_j+1)^2$。前三项是 $104040,\ 1040808040,\ 10408121208040$。严格界 $10^{4j+1}<n_j<10^{4j+2}$ 说明 $n_j$ 有 $4j+2$ 位且不是十的幂。参数每增大一次，位数增加四位。

设 $T=10^{2j+1}$，$A=1010S_j+10$，$B=200S_j+1$。由 $99S_j+1=100^j$ 得 $A^2+1=B^2+T^2$，而十进制重复一次的位移因子恰为 $T^2$。把 $n_j$ 重复 $r\ge1$ 次再追加 1，所得整数 $C$ 满足

$$(T^2-1)C=(AT^r-B)(AT^r+B).$$

两个因子都在 $0$ 与 $C$ 之间。取 $d=\gcd(C,AT^r-B)$。若 $d=1$，由上式消去与 $C$ 互素的左因子，得到 $C\mid AT^r+B$，违反右因子的严格界。因此 $1<d<C$ 且 $d\mid C$。这给出对每对正参数都适用的取因子算法；满足 $a(n)=0$ 且不是十的幂的正整数构成无限集。[Lean 证明](OEISA086766Family.lean)

脚本对 $1\le j,r\le8$ 的 64 对参数逐项生成十进制字符串，与几何和得到的候选数比对，再输出真因子和余因子。例如，$1040401=10301\times101$，$1040401040401=1245421\times835381$。[运行 verify_family.py](verify_family.py)

2022 年，Mersenneforum 用户 sweety439 已指出，把一个零值输入重复拼接仍给出零值输入，并给出从 100 生成 100100、100100100 等例子。上述参数族沿着已公开的 104040 平方差恒等式构造，实验复核了这条具体公式及其真因子算法。无穷多个反例的存在已有更早记录。[2022 年讨论存档](https://archive.ph/zao2Y) · [OEIS 原始条目与署名](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A086/A086766.seq) · [104040 的公开证明](https://github.com/google-deepmind/formal-conjectures/pull/8408)

整库运行 `lake build` 及逐项公理审计通过，覆盖 248 个 Lean 文件、9 份原题锁和 1,553 项公理报告。[完整审计](../../state/audits/2026-11-29-families-and-equivalence.txt)

```text
'OEISA086766Family.infinitely_many_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEISA086766Family.familyCandidate_gcd_familyLeft_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 任意零值输入的拼接闭包

已形式化 sweety439 在 2022 年提出的一般闭包：若正整数 n 的函数值为零，重复拼接 n 的十进制表示任意正数 k 次，所得整数的函数值仍为零。设 n 有 d 位；拼接后长度正好是 dk。再重复 r 次所测试的数，恰等于从原数直接重复 kr 次所测试的数，因此素数候选仍为空。[Lean 证明](OEISA086766RepeatClosure.lean) · [2022 年讨论](https://archive.ph/zao2Y)

本节随 1,621 项公理报告通过全库检查。[全库原始记录](../../state/audits/2026-11-29-prime-gap.txt)

```text
'OEISA086766RepeatClosure.repeatBlock_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Adversarial Review

正整数 104040 满足排除十的幂的条件。证明对任意正连写次数构造真因子，覆盖定义中的无限量词。OEIS 已记载猜想为假；2026-11-27 的上游记录还明确给出 104040、750760、相同的平方差分解和 Palomar 形式化编号。见证及核心代数方法均已有公开出处。[OEIS](https://oeis.org/A086766) · [带证书和署名的上游记录](https://github.com/google-deepmind/formal-conjectures/pull/8408)

Grade: Known-Formalized

审稿人 `/root/referee_fidelity` 已核对新收据、声明及原始公理输出。四项审查均通过。核对目标为 `OeisA86766Counterexample.conjecture2_universal_false`，与原声明的关系是 `negation`。[完整独立意见](REFEREE.md) · [署名记录](review.json) · [原始内核输出](../../state/audits/2026-11-29-flagship-round1.txt) · [本题收据](../../state/referee-kernel/OeisA86766_conjecture2.json)
