# A092243 · 素数间隙拔河

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Solved**

从第 2 步起，把相邻两个素数间隙作比较。后一个间隙大则得 1 分，小则扣 1 分，一样则维持原分。原题问累计分数在第 250000 步之后能否再变成正数。 [固定原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/92243.lean#L88)

```lean
theorem conjecture1 : ∃ n > 250000, a n > 0
```

这张卡来自公开见证的定向复核。Joe Pe 的 Prime Puzzle 271 收录了第 261150 步的正分。wiseguy325 在 PR 8626 提供用位筛进行内核复算的 Lean 证明。[原题资料及数值](https://www.primepuzzles.net/puzzles/puzz_271.htm) · [公开形式化](https://github.com/google-deepmind/formal-conjectures/pull/8626)

按上游从 0 开始的素数编号，两份独立筛法得到第 261150 个编号对应 3666581。计数是 126044 次变大、126043 次变小、9062 次持平，总计 261149 次比较，最终得分为 1。前一步是素数 3666539，得分为 0。Lean 已核验该步得分严格为正，因而得到原题要求的存在见证。下节的 Lean 证书进一步核验了精确得分。[逐项检查脚本](verify.py) · [Lean 证明](PrimeGapTug.lean)

上游的 primeGap、a 和存在命题已逐项锁定。全库 lake build 与公理检查通过；本次覆盖 11 份原题锁、1,621 项公理报告和 256 个 Lean 文件。[完整审计输出](../../state/audits/2026-11-29-prime-gap.txt)

```text
'OeisA92243.conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA92243.positive_at_261150' depends on axioms: [propext, Classical.choice, Quot.sound]
```

通过位筛检查时，一般计分恒等式将原题的符号和精确写为 1 加掩码内的上升数再减下降数。这一分来自被奇素数筛排除的最初三个素数 2、3、5。另作数值复算，在第 500000 步得到 241837 次上升、241320 次下降、16842 次持平，总分 517。[一般恒等式](PrimeGapExact.lean) · [两端点独立复算](verify_exact.py)

两条独立内核证书分别给出第 261150 步得分恰为 **1**、第 500000 步得分恰为 **517**。每份证书先核验压缩位筛中的上升和下降次数，再套用一般计分恒等式。较大端点使用的最后一个素数是 7368791。[第 261150 步](PrimeGapFirstScore.lean) · [第 500000 步](PrimeGapSecondScore.lean)

整库构建及公理检查通过。本轮核对 14 份原题锁、274 个 Lean 文件，取得 1,728 项公理输出。[完整验证记录](../../state/audits/2026-11-29-rudin-apery.txt)

```text
'OeisA92243Exact.score_at_261150' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA92243Exact.score_at_500000' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Adversarial Review

锁定的目标只要求在第 250000 步之后至少一次取正分。第 261150 步满足严格不等式；按零基 `Nat.nth` 编号，该步使用的末素数为 3666581，即通常一基编号的第 261151 个素数。数值见证已载于 Prime Puzzle；主证明复用了 Chris Wiseman 的位掩码筛。[Prime Puzzle 271](https://www.primepuzzles.net/puzzles/puzz_271.htm) · [同题的公开 Lean 证明](https://github.com/google-deepmind/formal-conjectures/pull/8626)

Grade: Known-Formalized

审稿人 `/root/referee_sequences` 已核对新收据、声明及原始公理输出。四项审查均通过。核对目标为 `OeisA92243.conjecture1`，与原声明的关系是 `same`。[完整独立意见](REFEREE.md) · [署名记录](review.json) · [原始内核输出](../../state/audits/2026-11-29-flagship-round1.txt) · [本题收据](../../state/referee-kernel/68cf84526905ad777f93.json)
