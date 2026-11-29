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
