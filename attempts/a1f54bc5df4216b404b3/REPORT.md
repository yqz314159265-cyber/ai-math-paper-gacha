# Erdős Problem 1189, part III: a size-five boundary certificate

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

Date: 2026-11-29
Source snapshot: `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`
Source declaration: `Erdos1189.erdos_1189.parts.iii` in `FormalConjectures/ErdosProblems/1189.lean`.

## Exact target and scope

The source defines

```lean
maxReciprocalSum k := sSup {s | ∃ M, IsIrreducibleCoveringSet M ∧ M.card = k ∧
  s = ∑ m ∈ M, (m : ℝ)⁻¹}
```

and asks for `maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer`. The source leaves
`erdos_1189.parts.iii.answer : ℕ → ℝ` as `sorry`; it does not set the answer to `log k`.
The growth `Θ(log k)` is a natural candidate: it is claimed in two 2026 proposed solutions,
but the claim pages I inspected report that neither has been adopted or independently
reviewed. The first describes a Lean release with a base-64 lower construction; the second
is a manuscript. This report establishes a finite boundary case only.

The formalized problem fixes the **cardinality** `k`. Erdős's 1980 survey instead asks for
the maximum reciprocal sum when the largest modulus is at most `x`. These are related
formulations, but they are not the same quantified statement.

## A checkable boundary case: `k = 5`

Take

```text
M = {2, 3, 4, 6, 12}
```

and assign residues

```text
0 mod 2, 1 mod 3, 3 mod 4, 5 mod 6, 9 mod 12.
```

The even residues modulo 12 lie in `0 mod 2`. The six odd residues are covered by the
remaining four classes: `1,7` by `1 mod 3`, `3,7,11` by `3 mod 4`, `5,11` by `5 mod 6`,
and `9` by `9 mod 12`. Thus every integer is covered.

Irreducibility requires more than showing that each displayed class is necessary for this
one assignment. `N12Check.lean` kernel-checks, by finite reduction, that none of the five
maximal proper subsets covers the twelve residue representatives for **any** fresh residue
assignment. Its `no_nat_cover` corollaries state the same failure for all natural numbers:
if a residue assignment covered every natural, it would cover the representatives
`0,…,11`. Any smaller proper subset can be extended to one of these maximal subsets by
choosing arbitrary residues for the added moduli; adding classes preserves a cover. Thus
the five maximal-subset checks exclude all proper subsets, including after residues are
rechosen. This is the finite irreducibility argument for the natural-number formulation;
identifying it with the source predicate uses its periodic congruence definition. The
standalone module does not import the upstream Formal Conjectures predicate.

`n12_certificate.py` independently checks all 31 proper subsets and all 3,732 fresh
assignments, each over that subset's full least-common-multiple period. It is a reproducible
cross-check, not the kernel proof. The script uses only the Python standard library and
prints exact counts.

The reciprocal sum is

```text
1/2 + 1/3 + 1/4 + 1/6 + 1/12 = 4/3.
```

Together the covering witness, finite irreducibility check, and reciprocal sum give the
lower bound `maxReciprocalSum 5 ≥ 4/3` under the source's congruence-covering definition.
This does not determine the maximum over all five-element sets and does not establish the
asymptotic target.

## General upper bound and difficulty reassessment

For any `k` distinct integers `1 < n₁ < … < nₖ`, one has `nᵢ ≥ i+1`. Hence

```text
sum 1/nᵢ ≤ sum_{j=2}^{k+1} 1/j = H_{k+1} - 1 ≤ log(k+1).
```

This gives the logarithmic upper bound without using covering or irreducibility. The hard
side is a lower construction with logarithmic reciprocal mass while retaining the
irreducibility condition against all fresh residue choices. The source type has an
unfilled answer, and the existing external constructions are substantial. I rate a fresh
independent proof **T3**, rather than T1. The first-pass score was not a reliable difficulty
estimate because it ignored the unresolved `*.answer := sorry` target.

The published BBMST paper concerns the count of minimal covering systems. Its result
provides an accepted partial upper bound on the number of irreducible modulus sets; it does
not by itself prove the reciprocal-sum lower bound. The 2026 full-solution claims are useful
proof leads, not acceptance evidence.

## Reproduction

From the repository root:

```powershell
python -B attempts/a1f54bc5df4216b404b3/n12_certificate.py
lake env lean attempts/a1f54bc5df4216b404b3/N12Check.lean
```

`N12Check.lean` kernel-checks the 12-residue covering table, five maximal-subset
noncovering results, and exact reciprocal sum. `n12_certificate.py` checks every proper
subset/assignment and serves as a transparent independent finite cross-check.

## Status and AI assistance

Status: finite `k=5` lower-bound certificate prepared; no asymptotic resolution is claimed.
The Lean statements and Python enumeration were AI-assisted and should be reviewed against
the pinned source definition before publication. The Lean checker proves the finite
congruence facts in its own module; it does not import or assert the upstream `answer` or
formalize the source-predicate translation.

## References

- [Pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/1189.lean)
- [Problem 1189 and formulation/status notes](https://erdosproblems.ai/wiki/problems/covering_systems/E1189)
- [Snyder's 2026 Lean solution claim](https://erdosproblems.ai/wiki/problems/covering_systems/E1189/claims/2026_07_13_snyder)
- [Pickhardt's 2026 manuscript claim](https://erdosproblems.ai/wiki/problems/covering_systems/E1189/claims/2026_07_28_pickhardt)
- [Balister–Bollobás–Morris–Sahasrabudhe–Tiba, *The structure and number of Erdős covering systems*](https://ems.press/journals/jems/articles/11115715)

## 2026-11-29 公理审计

本题的辅助引理通过整仓构建，原题状态为 **Partial**。[全部公理输出](../../state/audits/2026-11-29-v1.txt)

```text
'Erdos1189N12.reciprocal_sum_eq_four_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
```
