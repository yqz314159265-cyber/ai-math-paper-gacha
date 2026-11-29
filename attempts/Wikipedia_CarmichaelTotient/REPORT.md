# Carmichael totient sprint

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

Date: 2026-11-29
Source: [Pinned upstream declaration](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Wikipedia/CarmichaelTotient.lean)
Upstream result: `CarmichaelTotient.charmichaelTotient`, tagged `category research open`.

## Formal result

`CarmichaelSprint.Original` copies the upstream target with the same implicit
positive input and the same `CarmichaelTotientFor` proposition. The standalone
Lean module proves `CarmichaelSprint.counterexample_divisible_by_four`: if a
positive input has no distinct preimage under Euler's totient, then it must be
divisible by four. Odd inputs use the mirror `φ(n) = φ(2n)`. Inputs congruent
to 2 modulo 4 use the odd half `m=n/2`, for which `φ(2m)=φ(m)`.

For an even base (m) coprime to 3, both (2m) and (3m) have totient
(2φ(m)). If 4 divides (n) and 3 does not, replace (n) by (3n/2).
If 4 divides (n) and 3 divides it exactly once, replace it by (2n/3).
Thus any positive counterexample must be a multiple of **36**.
`CarmichaelSprint.counterexample_divisible_by_thirty_six` passed the warning-as-error Lake build.

## Finite exact check

`enumerate_witnesses.py` computes totients by an exact integer sieve and checks
the explicit witness constructions through 100,000. It verifies 97,223 pairs:
50,000 odd inputs, 25,000 inputs congruent to 2 modulo 4, 16,667 exchanges
that replace 2 by 3, and 5,556 exchanges that replace 3 by 2.
The 2,777 remaining inputs are exactly the positive multiples of 36.

Run with `python enumerate_witnesses.py`. Expected summary is saved in
`enumeration_results.json`.

## Provenance and license

The Lean source retains the upstream Apache 2.0 notice. The sprint file is an
AI-generated standalone formalization dated 2026-11-29. The upstream statement
and its open status are attributed to the Formal Conjectures source cited above.

## 2026-11-29 公理审计

本题的辅助引理通过整仓构建，原题状态为 **Partial**。[全部公理输出](../../state/audits/2026-11-29-v1.txt)

```text
'CarmichaelSprint.counterexample_divisible_by_thirty_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Prime-square constraints

Any positive counterexample must be divisible by $2^2 3^2 7^2 43^2=3,261,636$. The proof first uses the established divisibility by 36. If 7 is missing, replacing a factor 6 by 7 preserves the totient. If 7 occurs exactly once, the inverse replacement preserves it. This forces $7^2$. Repeating the two exchanges between 42 and 43 forces $43^2$. These are classical necessary conditions described by Kevin Ford, following Carmichael and Klee. The experiment formalizes these exchanges on its locked Mathlib version. [Ford, *The distribution of totients*, §7.3](https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf)

本轮整仓检查通过。该定理的内核输出如下。[本轮全部 1,483 项公理输出](../../state/audits/2026-11-29-serial-numbers.txt)

```text
'CarmichaelSprint.counterexample_divisible_by_3261636' depends on axioms: [propext, Classical.choice, Quot.sound]
```
