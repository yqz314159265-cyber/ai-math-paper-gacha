# Rudin 问题 · 最大平方项数的公差唯一性

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · 本仓验证状态 **Statement-Bug**

固定卡池断言，对每个 N≥6，只要一个合格等差数列前 N 项中的平方数个数达到最大值，公差就等于 24。此次定向复核保持该断言和极值的定义。[固定原题](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/RudinsConjecture.lean)

```lean
theorem rudins_conjecture_unique (N : ℕ) (hN : 6 ≤ N) (q a : ℕ)
    (hqa : IsNontrivial q a) (hmax : Q N q a = Qmax N) : q = 24
```

Terry-cyx 指出公差 120、首项 49 的前六项中有四个平方数：49、169、289 和 529。Kuberwastaken 在该议题中给出了 Lean 证书。Deicyde 的拉取请求提出恢复原论文的指标范围。本实验依据同一数学思路独立编写反证，已在固定版本上编译。[问题记录](https://github.com/google-deepmind/formal-conjectures/issues/4568) · [修正指标范围的提案](https://github.com/google-deepmind/formal-conjectures/pull/5512)

原论文对唯一性另有指标范围和等价条件。这次复核针对卡池的全称量词；有关平方个数随项数怎样增长的 Rudin 猜想是另一个命题。[原论文](https://arxiv.org/abs/1301.5122)


## 长度七的独立反证

在 N=7 时，初项 49、公差 120 也产生四个平方项。相同长度的公差 24 至多有四个平方项。若所有最优公差都是 24，取到的最大值便至多是四，而这一组公差 120 的参数也必须达到最大值，得到矛盾。[Lean 定理](RudinSevenPointwise.lean) · [逐项内核公理输出](../../state/audits/2026-11-29-native-inventory.txt)

## 六项反证

若所有达到最大值的公差均为 24，先取一条达到最大值的数列。这样的数列存在，因为合格数列的平方项数构成自然数中的非空有界集。对公差 24，凡相邻两项都是平方数，较小项至多为 25。首项大于 25 时，把六个位置按相邻两项配成三组，每组至多有一个平方。首项在 1 到 25 时，内核逐一检查，最多得到四个平方。假设因而推出最大值至多为 4。

公差 120、首项 49 既满足互素等条件，又在位置 0、1、2、4 给出四个平方。这使它也达到假设下的最大值，与公差必须为 24 矛盾。整个反证无需为任意公差另证一个四平方上界。[Lean 反证](RudinLiteralRefutation.lean) · [整数复算](verify.py)

整库构建及公理检查通过。本轮核对 14 份原题锁、274 个 Lean 文件，取得 1,728 项公理输出。[完整验证记录](../../state/audits/2026-11-29-rudin-apery.txt)

```text
'RudinLiteralRefutation.disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RudinLiteralRefutation.step24_count_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Adversarial Review

独立审稿人否决把这张卡记作 Rudin 猜想的反例。固定声明要求所有 N≥6 的最优公差都为 24；原论文的唯一性结论只涉及特定长度，并在相应定理中按等价关系识别数列。N=6 的见证攻击的是卡池多加的量词。Lean 的反证可独立重放。[题干漏洞分析](STATEMENT_BUG.md) · [原论文](https://arxiv.org/abs/1301.5122)

Grade: Statement-Bug

审稿人 `/root/referee_fidelity` 已核对新收据、声明及原始公理输出。题干保真未通过；内核证书保留为固定声明的字面反证。核对目标为 `RudinLiteralRefutation.disproved`，与原声明的关系是 `negation`。[完整独立意见](REFEREE.md) · [署名记录](review.json) · [原始内核输出](../../state/audits/2026-11-29-flagship-round1.txt) · [本题收据](../../state/referee-kernel/39209ab27a2020066ae2.json)
