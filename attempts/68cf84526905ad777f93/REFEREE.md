# Independent hostile referee report — OEIS A092243

Referee identity: separate hostile referee, not a solution author. I inspected the pinned upstream source, card files, recorded local audit output, and public OEIS / Prime Puzzle / Formal Conjectures records independently. I independently inspected the pinned source, card, public prior records and native receipt. I ran the receipt verifier only; I did not run a second Lean/Lake build.

## Decision

**Grade: Known-Formalized. No veto of the mathematical claim.** The existential statement is true and precisely matches the source definition, but both the numerical fact and an essentially identical formal proof predate this card. This is a reproducibility/attribution check, not a novel result.

## Four verdicts

- **formalization_fidelity — PASS.** Pinned upstream revision `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8` defines `primeGap n = nth Prime n - nth Prime (n-1)` using zero-based `Nat.nth`, and `a n` sums signed changes for `k ∈ [2,n]`, with `a 0 = a 1 = 0`. The card theorem is `∃ n > 250000, a n > 0`. This is exactly OEIS A092243's “some n > 250000?” question, translated consistently: the OEIS stage `n` uses one-based primes `prime(n)` and `prime(n+1)` for the new gap; these correspond to zero-based `Nat.nth` indices `n-1` and `n`. At `n=261150`, the formal sum has 261149 comparisons, from `k=2` through `261150`; it is not off by one. The known endpoint is `Nat.nth Nat.Prime 261150 = 3666581`, which is the 261151st prime under conventional one-based numbering; the previous value is `Nat.nth Nat.Prime 261149 = 3666539` (the 261150th prime). OEIS / Prime Puzzle calls this stage `n=261150` because its stage-k comparison uses the next one-based prime pair. Its score is `+1`.
- **anti_vacuity — PASS.** Witness is explicit `261150`; `261150 > 250000` and score is strictly positive. It is neither an empty-index nor a degenerate-boundary proof. The exact-score certificates use bitmask counts `126043` up and `126043` down with the documented baseline `+1`, hence score 1. This reconciles the independent full count `126044` versus `126043` (the first rise is baseline-excluded from the bitmask).
- **prior_art — PRIOR ART FOUND.** OEIS A092243 itself records the question and the `n=261150` positive value. Joseph L. Pe's Puzzle 271 page states `s=1` at `n=261150` and reports the endpoint primes; this public computational result substantially predates the card. More directly, wiseguy325's public Formal Conjectures PR #8626, opened Nov 29, 2026, explicitly proves this same theorem at this same witness using a Lean bit-parallel prime-gap sieve. The card's `PrimeGapTug.lean` identifies the same public commit `54267a25f086f90cd2202cc123ed10397c0a0428`; its proof is a direct instantiation of `primeGapTugOfWar_pos_of_bitmask`. Attribution must distinguish re-verifying/packaging the kernel proof from discovering the witness or proving the theorem first.
- **kernel_reproducibility — PASS.** Read-only evidence: the card's `PrimeGapTug.lean`, `PrimeGapBitmask.lean`, and exact score files are present; the saved `2026-11-29-prime-gap.txt` audit says `Audit passed: lake build`, locks the OEIS source SHA-256 to the theorem with relation `same`, and records only `[propext, Classical.choice, Quot.sound]` for the theorem and witness. `PrimeGapFirstScore.lean` checks exact score 1, and the second exact-score module checks 517 at 500000. I independently ran `python engine/referee_kernel.py --root . verify --attempt 68cf84526905ad777f93`; it returned exit 0 and `OeisA92243.conjecture1 same 5178 reports`. The v2 archive binds the live claim/material identity and confirms target `PrimeGapTug.OeisA92243.conjecture1`, relation `same`, classification `solved`, exact source dependency copies, `lake_build_exit=0`, and receipt SHA-256 `7762bc7b7b6d8481678f02951b6d383d8d487e1534d4ac15e4c4cd56ec2ce99d`. The transcript digest matches its archived hash. The pinned flagship audit reports 5,178 axiom outputs across 292 Lean files and inventories 5,149 module-owned theorem constants; the target theorem has only `[propext, Classical.choice, Quot.sound]`. No second Lean/Lake build was run by this referee. Local Python checks are ancillary and do not replace the kernel proof.

## Hostile checks / limits

- The OEIS definition treats equal adjacent gaps as no score change; Lean's `Int.sign` handles equality as zero. No error found.
- No unexplained use of `n = 0`, the zero prime gap, or a truncated index appears in the witness proof; its theorem has `n = 261150` and the general bitmask lemma bridges the score to the indexed prime sequence.
- Public PR #8626 was shown as open and with no reviews at the accessed snapshot. Its PR description reports `rfl` and standard axioms; the local saved audit supplies a separate clean whole-project audit receipt, but does not prove the PR merged.
- This result settles only OEIS A092243's first question / `conjecture1`; it says nothing about boundedness or infinitely many positive/negative terms in `conjecture2`–`conjecture5`.

## Search record (UTC date 2026-11-29)

Queries recorded: `site:oeis.org/A092243 A092243 comments`; `"A092243" prime gap`; `site:github.com/google-deepmind/formal-conjectures/pull/8626 A092243`; `site:primepuzzles.net/puzzles/puzz_271.htm Prime Gap Tug of War 261150`.

Sources:

- OEIS A092243, including offset, definition, checked range and questions: https://oeis.org/A092243
- Joseph L. Pe, Prime Puzzle 271, historical numerical solution and endpoint: https://www.primepuzzles.net/puzzles/puzz_271.htm
- wiseguy325, Formal Conjectures PR #8626 (opened Nov 29 2026; exact theorem, endpoint, approach, commit and PR status): https://github.com/google-deepmind/formal-conjectures/pull/8626
- Pinned upstream source: [Pinned upstream source](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/92243.lean) at the revision above.
- Card theorem and raw local kernel dependencies: Project-relative card sources: `attempts/68cf84526905ad777f93/PrimeGapTug.lean`, `PrimeGapBitmask.lean`, `PrimeGapExact.lean`, `PrimeGapFirstScore.lean`, and `PrimeGapSecondScore.lean`.
- Saved local receipt: Project-relative saved audit: `state/audits/2026-11-29-prime-gap.txt`.


