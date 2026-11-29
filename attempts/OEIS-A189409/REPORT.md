# 前九个素数的乘积平方加一含有平方因子

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Disproved**（仅指本报告所列原题声明）

John M. Campbell 问，前 $n$ 个素数的乘积平方加一是否总是无平方因子。锁定的上游版本将 `OeisA189409.conjecture_1` 标记为 research open。l4rp7 已在 2026 年 11 月 28 日公开给出 $n=9$ 的反例。此处重建同一反例的 Lean 证书，实验成果是独立复核；应将反例的公开发现归于在先来源。[原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/189409.lean) · [l4rp7 的证明](https://github.com/google-deepmind/formal-conjectures/pull/8598)

## 原题和反例

```lean
theorem conjecture_1 : ∀ n : ℕ, Squarefree (a n)
```

这里 $a(n)=(\prod_{i<n}p_i)^2+1$，$p_0=2$。前九个素数的乘积为 223092870，故

$$
a(9)=49\,770\,428\,644\,836\,901
    =29^2\cdot59\,180\,057\,841\,661.
$$

Lean 先根据小于相应素数的素数个数算出第六至第九个素数，再在自然数中核验上述乘积。由于 29 是素数，29 的平方整除 $a(9)$ 已足以否定原题。相邻的 `conjecture_2` 询问素数项是否无穷，属于另一条声明。[证明文件](PrimorialSprint.lean)

## 独立计算与机器验证

从仓库根目录运行以下命令，可重放有限搜索并重建目标模块：

```powershell
python attempts/OEIS-A189409/search.py
lake build PrimorialSprint
```

对 $0≤n≤32$ 及所有不超过 1000 的素数 $q$，唯一满足 $q^2\mid a(n)$ 的组合是 $(9,29)$。搜索上界只约束这份枚举；反例证书是自然数中的精确等式。

整仓 `lake build` 通过。审计器核对了上游原题和两个依赖定义，并把 `OeisA189409.disproved` 检查为完整原题的否定。此次共审计 238 个 Lean 文件及 1,445 项公理输出。[本轮完整输出](../../state/audits/2026-11-29-v1.txt)

```text
'OeisA189409.disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
```
