# A242174 · 广义 Franel 数的新素因子

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

第 65 轮从 A130911、Erdős 70 和 A242174 第二猜想中抽中第三项。定义 $f_r(n)=∑_{k=0}^n C(n,k)^r$。一个素因子若在此前任何正指标项中都未出现，就称为新素因子。原题问：对每个 $r>2$，是否从某一阈值开始每一项都有新素因子？[固定 Lean 原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/242174.lean) · [OEIS](https://oeis.org/A242174)

```lean
theorem conjecture_2 (r : ℕ) (hr : 2 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → primitivePrimeDivisorFranel r n ≠ 1
```

## 内核核准的 45 个参数对

对 3≤r≤5、1≤n≤15，原题定义返回 1 当且仅当 (r,n)=(5,4)。其余 44 项各给一个 d>1，它整除当项且与此前各项互素。Lean 由 d 的一个素因子给出所需的新素因子，再核验整张表无遗漏。五阶的任何有效阈值因此至少为 5。[互素证书](FranelCoprimeWitness.lean) · [完整分类](FranelFiniteClassification.lean) · [逐项内核公理输出](../../state/audits/2026-11-29-native-inventory.txt)

## 计算实验

对 $3≤r≤16$ 和 $1≤n≤500$ 的全部 7,000 对参数，只有 $(5,4)$ 没有新素因子。此时 $f_5(2)=34=2·17$ 而 $f_5(4)=9826=2·17^3$。所以五阶的阈值若存在，至少是 5。这与“充分大”这一量词相容。

为避免对大数逐项做素因数分解，程序维护此前所有正指标项的乘积 $B$。从本项 $a$ 反复除去 $\gcd(a,B)$，直到剩余因子与 $B$ 互素。最后的剩余因子大于 1 等价于至少存在一个新素因子。这个方法能判定是否出现新素数，不用计算最小者的具体值。

复核命令为 `python probe.py --max-n 500 --orders 3 4 5 6 7 8 9 10 11 12 13 14 15 16`。脚本也逐项对照了不超过 101 的 26 个素数上的 Lucas 数位同余。[计算脚本](probe.py)

## 数位路线

广义 Apéry 数的 Lucas 同余在此给出 $f_r(n)≡f_r(n\bmod p)f_r(⌊n/p⌋)\pmod p$。当 $n≥p$ 而 $p$ 整除左边，两个比 $n$ 更小的指标中至少有一个已被 $p$ 整除。指标 0 的值恒为 1，故首次出现的素数必须大于其出现指标。已用 Lean 编译这一数位同余及其后果：对 r>0，若素数 p 首次出现在指标 n，则 p>n。若 p−1 整除 r 且 r>0，p 就是 fᵣ(p−1) 的新素因子；若 p>2 且 r 对 p−1 的余数是 1，p 永远不整除任何一项。这些条件可构造或排除指定的 p，仍未保证每个充分大的 n 都有新素因子。[数位同余](FranelLucas.lean) · [首次出现](FranelFirstOccurrence.lean) · [指数剩余类](FranelFermat.lean) · [Krattenthaler 与 Müller 关于广义 Apéry 数的论文](https://doi.org/10.1016/j.jnt.2014.08.016)

上一轮全库核验结果为 `Audit passed: lake build; 15 source claims; 5178 axiom reports; 292 Lean files scanned; 5149 module-owned theorem constants inventoried.`。[完整公理输出](../../state/audits/2026-11-29-flagship-round1.txt)

## 低阶边界已形式化

新增 `FranelOrderTwo.lean` 证明二阶 Franel 数等于中央二项式系数，并刻画其新素因子：对 `n≥2`，第 `n` 项有新素因子当且仅当 `2n−1` 是素数。因此 `n=3t+2`（`t≥1`）处始终没有新素因子，并且这样的指标任意大，排除了把原猜想的指数范围放宽到 `r=2`。

新增 `FranelSmallOrders.lean` 处理 `r=0,1`：零阶项为 `n+1`，新素数恰在该项本身为素数时出现；一阶项为 `2^n`，对 `n>1`，其素因子 2 已在更早正指标出现，所以没有新素因子。这些边界结论与原猜想要求 `r>2` 相符，不构成对原猜想的反例。

本轮全库构建通过，核对 17 个源声明，扫描 297 个 Lean 文件，盘点 5,221 个定理常量并取得 5,253 项公理输出。[内核逐项输出](../../state/audits/2026-11-29-post-review-draw.txt)
