# Erdős Problem 1056: equal factorial residues and interval products

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

## Exact local proposition

The locked upstream source is
[Erdős Problem 1056](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/1056.lean),
SHA-256 `85EDDA291CE75626334CCFABAC451904C33D07B56C6003060310ECD2881E645B`.
Its definition is

```lean
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc)
      (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]
```

and the open theorem is

```lean
∀ k ≥ 2, ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ)
  (_ : StrictMono boundaries), AllModProdEqualsOne p boundaries
```

Thus there are exactly `k` consecutive half-open intervals. This attempt does
not prove the universal theorem.

## Factorial-residue characterization

Fix a prime `p`, an integer `k ≥ 1`, and strictly increasing boundaries
`1 ≤ b₀ < ⋯ < bₖ ≤ p`. Put `r_j = j! mod p` for `0 ≤ j < p`. Then

```text
all k interval products on [bᵢ,bᵢ₊₁) are 1 mod p
iff
r_(b₀−1) = r_(b₁−1) = ⋯ = r_(bₖ−1).
```

For each adjacent pair, the exact integer identity is
`(bᵢ₊₁−1)! = (bᵢ−1)! · ∏_{n=bᵢ}^{bᵢ₊₁−1} n`. Reducing modulo `p` gives the
forward implication. For the reverse implication, each `(bᵢ−1)!` is a unit
modulo `p`, since `bᵢ−1 < p`; cancel it from the reduced identity. Therefore,
for fixed `p`, the largest attainable `k` equals the largest multiplicity of
any residue among `0!,1!,…, (p−1)!`, minus one. Every smaller positive `k` is
obtained by selecting `k+1` indices from a bucket of maximal multiplicity.

`check_k4.py` implements this bucket scan in one pass through all factorial
indices for each prime tested. It checks every prime `p ≤ 71` and finds the
maximum bucket at `p=71`: residue `70`, factorial indices
`7, 9, 19, 51, 61, 63, 70`. Thus `k=6` is witnessed by boundaries
`(8, 10, 20, 52, 62, 64, 71)`. The six exact interval products are

```text
72, 335221286400, 12751181494974242672092286794556208316416000000000,
327234915316108800, 3906, 6041824588800,
```

and each is `1 mod 71`. The same bucket gives witnesses for each `k=2,…,6`
by taking an initial subsequence of the listed indices.

The earlier `p=17`, `k=4` instance remains in the script as a regression
check, with boundaries `(1, 2, 6, 12, 16)` and interval products
`1, 120, 332640, 32760`, all `1 mod 17`.

## Scope and provenance

The upstream problem page/discussion reports finite examples through `k=14`.
This computation neither independently replays those larger examples nor
surpasses them; it gives a separately reproducible `k=6` witness at the small
prime `71`. References: [Erdős Problem 1056](https://www.erdosproblems.com/1056),
[reported least-prime sequence A060427](https://oeis.org/A060427).

The upstream docstring says `I₀,…,Iₖ` and “mod n”, which conflicts with the
actual formal definition and theorem type above; this attempt follows the
definition and type. `Erdos1056Sprint.lean` copies the definition into an
independent namespace, declares that exact original proposition as
`originalProblem1056`, and formalizes the general criterion as
`intervalProduct_one_iff_factorial_modEq`. Its factorial interval identity is
`factorial_interval_identity`. It uses `Mathlib.Tactic` plus explicit modules
for vector notation, interval products, natural-number modular equivalence,
and prime-factorial coprimality. The converse cancellation uses the coprime
factor cancellation lemma for `Nat.ModEq`, so the criterion avoids ZMod casts;
the exact upstream source hash is recorded in the Lean source.
`lake build Erdos1056Sprint` completed successfully. The general modular
criterion and the full witness at (k=4) are kernel-checked. The kernel also verifies all six intervals and strict monotonicity for the seven boundaries 8, 10, 20, 52, 62, 64, and 71 at p=71.

**AI attribution:** OpenAI Codex (GPT-6) generated the Lean and Python artifacts
and this report. No independent human mathematical review is claimed here.

## 2026-11-29 公理审计

本题的辅助引理通过整仓构建，原题状态为 **Partial**。[全部公理输出](../../state/audits/2026-11-29-v1.txt)

```text
'Erdos1056Sprint.intervalProduct_one_iff_factorial_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Andersen's fourteen-interval example

J. K. Andersen reported fifteen factorials congruent modulo the prime 10,428,007. A one-pass integer recurrence recovered the common remainder 8,978,998, and all fourteen interval products reduced to 1. Trial division through 3,229 independently verified primality. The script checks the specific witness, including the shift from factorial index to half-open interval boundary. This computation verifies the witness only. Minimality and the conjecture for unbounded numbers of intervals remain unverified in this experiment. [Andersen's posted data](https://primepuzzles.net/problems/prob_027.htm) · [Replay](replay_andersen.py)

本轮整仓检查通过。该定理的内核输出如下。[本轮全部 1,483 项公理输出](../../state/audits/2026-11-29-serial-numbers.txt)

```text
'Erdos1056Sprint.k6_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
```
