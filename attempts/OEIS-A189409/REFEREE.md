# Independent hostile referee report — OEIS A189409 conjecture_1

Referee identity: separate hostile referee, not a solution author. I inspected the pinned upstream source, card files, saved local audit, OEIS entry, public issue / PR history, and the cited OEIS Open research record independently. I independently inspected the pinned source, card, public prior records and native receipt. I ran the receipt verifier only; I did not run a second Lean/Lake build.

## Decision

**Grade: Known-Formalized. No veto of the disproof.** The statement is false, and the formal counterexample correctly disproves it, but the exact counterexample and formalization were publicly available before this card. The card should not claim discovery priority. Another important prior source (OEIS Open) is explicitly acknowledged in the issue history, so attributing discovery solely to l4rp7 is incomplete.

## Four verdicts

- **formalization_fidelity — PASS.** Pinned upstream `FormalConjectures/OEIS/189409.lean` at revision `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8` defines `a n = (Nat.kthPrimorial n)^2 + 1`; upstream `Nat.kthPrimorial k` is the product for `i ∈ Finset.range k`. This uses the OEIS offset `0,1`: `n=9` means the first nine primes `2,...,23`, not the tenth. The card's explicit definition reproduces this, its `primorial_nine` theorem gives `223092870`, and its negation target `¬ (∀ n, Squarefree (a n))` is the exact logical negation of conjecture_1.
- **anti_vacuity — PASS.** The proof is a concrete witness at `n=9`. The arithmetic identity is `223092870^2+1 = 49,770,428,644,836,901 = 29^2 * 59,180,057,841,661`; `29` is prime and `29^2 ∣ a 9`, directly contradicting squarefreeness. The remainder is positive, and the Lean witness uses an explicit natural-number quotient. No excluded `n=0`, empty product, or false premise makes the contradiction vacuous. First-failure status is not needed for the disproof and must not be presented as a theorem from this certificate.
- **prior_art — PRIOR ART FOUND; DISCOVERY ATTRIBUTION NEEDS CORRECTION.** OEIS A189409 lists the `n=9` term, although its current comment still says squarefreeness is unknown. PR #8598 by l4rp7 (Nov 28, 2026) presents the same `29^2` certificate and records an independent checker. Earlier, issue #8336 by DevSingh05 (Nov 26) gave the same counterexample and then corrected the attribution: the OEIS Open project had already found it; the issue points to T. Adamczewski's arXiv:2608.11941 and `epoch-research/LeanOpenProblems-results` under `*/oeis_a189409_conjectures`. The arXiv preprint was submitted Aug 12, 2026, months before the card. Thus l4rp7's PR is a public formal prior, but is not the first public discovery; the OEIS Open attribution predates it. A subsequently located provenance bundle supplied the exact raw prior source, scores, metadata, and immutable introducing commit. The prior theorem negates the conjunction of squarefreeness and prime-infinitude; its proof directly derives the squarefreeness failure at n=9. Its `a` is defined as the product over `range n` of `Nat.nth Nat.Prime`, so the indexing aligns with this card. SafeVerify passed on Lean 4.27.0. The run is attributed to GPT-5.6 Sol (the repository commit author is tadamcz); this is accepted prior formal work, not a claim of independent authorship.
- **kernel_reproducibility — PASS.** Read-only evidence: card `PrimorialSprint.lean` contains elementary Lean proofs for the primorial, square divisor, and negation; its saved `2026-11-29-v1.txt` audit locks the exact source SHA-256 with relation `negation`, records theorem axioms `[propext, Classical.choice, Quot.sound]`, and has the saved audit's global `Audit passed: lake build` line. The prior OEIS Open run has a raw `SafeVerify check passed` score record at its introducing commit, alongside the exact Lean source and metadata; PR #8598 independently states its branch built, and comment by raunak2007 reports checking index convention, arithmetic, statement negation, and build. I independently ran `python engine/referee_kernel.py --root . verify --attempt OEIS-A189409`; it returned exit 0 and `OEIS-A189409.conjecture_1 negation 5178 reports`. The v2 archive binds the live claim/material identity and confirms target `PrimorialSprint.OeisA189409.disproved`, relation `negation`, classification `disproved`, exact source dependency copies, `lake_build_exit=0`, and receipt SHA-256 `f0a01348426ae4217eed39f268f18b5b67d1180dc28744939723a15313084349`. The transcript digest matches its archived hash. The pinned flagship audit reports 5,178 axiom outputs across 292 Lean files and inventories 5,149 module-owned theorem constants; the target theorem has only `[propext, Classical.choice, Quot.sound]`. No second Lean/Lake build was run by this referee. The finite `search.py` check only covers its explicit ranges and contributes no proof of universal claims; the counterexample certificate itself is an exact integer identity.

## Hostile checks / limits

- The mismatch between OEIS's primorial offset and generic prime numbering was checked explicitly: A189409's offset `0,1` makes `a(9)` the product of the first nine primes; `Nat.kthPrimorial 9` has nine factors.
- The proposition disproved is specifically “every term is squarefree.” The adjacent infinitude-of-primes conjecture_2 is not addressed.
- The Lean module establishes a composite square divisor, not full factorization of `a(9)`. Report wording `29^2 * cofactor` is exact; any stronger prime factorization claim would need separate certificates.
- Current OEIS text remains stale (`unknown`); public PR #8598 was open and had no listed review at the accessed snapshot. Formal correctness evidence must not be described as an OEIS update or merged upstream status.
- Report's “first nine primes” and counterexample arithmetic are sound. Discovery credit should mention OEIS Open / Adamczewski before describing the PR as an independent public formalization.

## Search record (UTC date 2026-11-29)

Queries recorded: `site:oeis.org/A189409 A189409 comments`; `"A189409" squarefree primorial comments`; `site:github.com/google-deepmind/formal-conjectures/pull/8598 A189409 l4rp7`; `"oeis_a189409_conjectures"`; `site:github.com/epoch-research/LeanOpenProblems-results "a189409"`; `"29^2" "A189409"`; then exact-path and introducing-commit verification in the provenance bundle.

Sources:

- OEIS A189409, formula, offset `0,1`, displayed terms and comments: https://oeis.org/A189409
- l4rp7, Formal Conjectures PR #8598, opened Nov 28 2026: https://github.com/google-deepmind/formal-conjectures/pull/8598
- Issue #8336, including Nov 26 correction that OEIS Open already found the counterexample and link to its result repository: https://github.com/google-deepmind/formal-conjectures/issues/8336
- Tom Adamczewski, *OEIS Open: How many conjectures can language models turn into theorems?*, arXiv:2608.11941; submitted Aug 12 2026: https://arxiv.org/abs/2608.11941
- Exact prior raw theorem, immutable introducing commit (2026-08-23 14:03:30 UTC): https://github.com/epoch-research/LeanOpenProblems-results/blob/df315a494182b45d2a2c016784cb732b3926dc7e/runs/oeis-lite-200usd-sol-nk5wh4g0vh3546nm/oeis_a189409_conjectures/Submission/Spec.lean#L13-L31
- Exact prior SafeVerify receipt: https://github.com/epoch-research/LeanOpenProblems-results/blob/df315a494182b45d2a2c016784cb732b3926dc7e/runs/oeis-lite-200usd-sol-nk5wh4g0vh3546nm/oeis_a189409_conjectures/scores.txt
- Run metadata (GPT-5.6 Sol, Lean 4.27.0, file/blob IDs): https://github.com/epoch-research/LeanOpenProblems-results/blob/df315a494182b45d2a2c016784cb732b3926dc7e/runs/oeis-lite-200usd-sol-nk5wh4g0vh3546nm/oeis_a189409_conjectures/info.json
- Public OEIS Open results repository: https://github.com/epoch-research/LeanOpenProblems-results
- Pinned upstream definition: [Pinned sequence definition](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/189409.lean) and [primorial definition](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean).
- Card theorem and saved receipt: Project-relative card source and saved audit: `attempts/OEIS-A189409/PrimorialSprint.lean`; `state/audits/2026-11-29-v1.txt`. The prior public theorem and SafeVerify receipt are linked above at their immutable introducing commit.




