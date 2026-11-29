# 有理数上椭圆曲线的秩是否无界

> **100% AI 自动生成的数学论文抽卡实验（AI-Generated Math Gacha）**
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Partial**

调度事件 94 从 1645 个可选的 T1/T2 声明中取出 879 个优先候选；三张候选卡分别是本题、Green 75 和 A159829 第二问。抽中本题后按数学难度重排至 T4。[调度记录](../../state/PORTFOLIO.json)

```lean
theorem unbounded_rank_conjecture (n : ℕ) : ∃ E : RatEllipticCurve, n ≤ E.rank
```

原题用有理数上的短 Weierstrass 方程 $y²=x³+Ax+B$。系数为整数，判别式非零；对每个素数 $p$，$p^4∣A$ 与 $p^6∣B$ 不能同时成立。秩取有理点群作为整数模的秩。问题要求对任意给出的 $n$ 构造一条秩至少为 $n$ 的曲线。[锁定的上游原文](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/EllipticCurveRank.lean)

Park、Poonen、Voight 和 Wood 的启发式模型预测秩大于 21 的曲线仅有有限多条。ICARM 第 273 号曲线给出了秩至少 30 的具体记录。一个见证与有限多个例外相容；原题的任意大秩仍待证明。[PPVW 原文](https://ems.press/journals/jems/articles/16228) · [ICARM 曲线与点坐标](https://elliptic-rank.icarm.cloud/curve/273)

当前研究按高度 $H=\max(4|A|^3,27|B|^2)$ 枚举约化曲线，并尝试证明一个必要条件：若秩无界，则任意给定的高度界之外仍可找到任意高秩的见证。枚举只记录方程和高度。
