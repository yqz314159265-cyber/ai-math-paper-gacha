# Independent referee report: OEIS A086766, conjecture 2

**Pass date:** 2026-11-29 (Asia/Shanghai)  
**Reviewer identity:** Codex subagent `/root/referee_fidelity`, assigned for an independent hostile review. This is independent of the local proof author's assessment; it is not an external human referee.  
**Scope:** the literal source statement and its definition at upstream `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`; comparison with OEIS history and public mathematical discussion; static inspection of existing proof/source receipts. No production files edited and no Lean runner invoked.

## Verdict

**Grade: Known-Formalized. Statement fidelity: pass.** The locked Lean declaration reproduces the OEIS conjecture credited to Farideh Firoozbakht on 2015-01-07: for positive `n` not equal to any `10^m`, `a(n) ≠ 0`. The OEIS entry already says this conjecture is false. More specifically, merged Formal Conjectures PR #8408 (2026-11-28) explicitly marks this exact conjecture disproved and links a Palomar formalization, identifying both `104040` and `750760` and giving the same difference-of-squares certificates inspected in the local proof. Thus neither the counterexample, identity, nor a formalized disproof is a novel candidate here. The local proof remains a separate implementation/reconstruction; it is not the first known formalization.

## Locked statement and fidelity

At the pinned source, `OeisA86766.a` sets `a(0)=0`; for positive inputs it takes the infimum of positive repeat counts `r` for which repeating the ordinary base-10 numeral of `n` exactly `r` times, then appending `1`, yields a prime. The source defines that repeated block as

`n * ∑ i ∈ Finset.range r, (10 ^ digits(n)) ^ i`,

then tests the resulting integer times 10 plus 1. In `ℕ`, the infimum of an empty set is zero, matching the prose “or 0 if no such number exists.” The locked theorem is exactly `n > 0 → (∀ m : ℕ, n ≠ 10^m) → a n ≠ 0`, corresponding to Farideh Firoozbakht's OEIS comment: “Conjecture: If n is not of the form 10^m then a(n) is nonzero.”

No extra quantified parameter, length cap, or degeneracy was found. The positive-input condition fits the sequence indexing convention and avoids the separately defined `a(0)`. The excluded powers include `10^0=1`; that is consistent with the formula, and merely excludes one case that is already true (`a(1)=1`). No leading-zero mismatch occurs for positive `n`: `Nat.digits` has exactly the ordinary decimal length, and the repeated-block sum has the advertised concatenation meaning.

## Independent nonvacuity and counterexample check

The local witness is `n=104040`, positive and not a power of ten (it is divisible by 3). Its six digits give the candidate

`C_r = 104040 * (1 + 10^6 + ... + 10^(6(r-1))) * 10 + 1`

for every positive `r`. Put `t=10^(3r)`. The geometric-sum identity gives `999999*C_r + 40401 = 1040400*t^2`, and

`(1020*t - 201)(1020*t + 201) = 1040400*t^2 - 40401`.

Thus `999999*C_r` is the product of those two factors. The inspected Lean proof establishes that each factor is positive and strictly smaller than `C_r` for every `r>0`; if `C_r` were prime it would divide one of them, impossible. Hence the prime-candidate set is empty and `a(104040)=0`. This is a genuine uniform proof, not a bounded search or a vacuous antecedent. This exact certificate is also in merged PR #8408, which additionally gives `n=750760` with `(2740*10^(3r)-149)(2740*10^(3r)+149)`.

The archived v2 native receipt was independently verified with the production `referee_kernel.py verify` command. It records an exit-0 whole-project Lake build, the exact pinned source and target polarity (`negation` / `disproved`), the candidate/build material identity, and the archived transcript. The raw transcript reports `OeisA86766Counterexample.conjecture2_universal_false` with `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx` or custom axiom in this target report. The transcript records 15 source locks, 5,178 axiom reports, 292 Lean files, and 5,149 module-owned theorem constants. I did not rerun Lean.

## Public history, credit, and novelty boundary

- OEIS A086766 live entry and internal record, inspected 2026-11-29: https://oeis.org/A086766 and https://oeis.org/A086766/internal. The record dates the initial sequence to Amarnath Murthy (2003-09-10). Ray Chandler added terms (2003-09-23). Derek Orr contributed high-value notes in 2014. M. F. Hasler marked the older broad “No term is zero” conjecture known wrong on 2015-01-08. Farideh Firoozbakht's 2015-01-07 comment both says many `a(n)=0` and proposes the narrower non-power-of-ten conjecture audited here. The narrower conjecture was thus proposed in a comment that had just established the broader statement's failure; it was not itself accompanied there by a refutation.
- Mersenneforum archive, post by `sweety439`, 2022-07-10: https://archive.ph/zao2Y (primary forum post; archive currently returned a rate-limit page on direct open, while indexed text was available). It gives the closure observation: if `a(n)=0`, then repeating the block `n` any positive number of times again has sequence value zero. Starting from `a(100)=0`, it explicitly lists `100100`, `100100100`, etc., which are not powers of ten. It also constructs zeros by repeated blocks `1010`, `101010`, etc. The post credits the argument to its account; it should receive priority for this explicit non-power counterexample family. The family is mathematically simple and the public source predates the local formalization by four years.
- N/A, explicitly: A086766 is a sequence question, not a Rudin-style arithmetic-progression problem. No relevant MathOverflow or underlying paper is cited by its upstream OEIS source. The sequence's OEIS record and its own comments are the primary source trail. A search for an A086766-specific MathOverflow paper/thread did not identify one; absence from this search is not evidence of nonexistence.
- Merged Formal Conjectures PR #8408, opened 2026-11-27 and merged 2026-11-28: https://github.com/google-deepmind/formal-conjectures/pull/8408. Its author `maxencefaldor` credits Farideh Firoozbakht's 2015 conjecture, marks it disproved, cites Palomar record `PALOMAR-2026-11-27-000028`, reports both `104040` and `750760`, gives the same factorization identity as the local proof for both, and states Lean kernel + NanoDa checking and standard axioms. This is decisive prior art for the local proof's exact witness and proof strategy. Priority for this Palomar formalization and the 750760 companion belongs to that public record and its credited contributor(s); the local project should not claim first formal disproof or novelty of the 104040 argument.
- I followed the Palomar link from #8408 and directly tried `https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000028`; the browser tool returned a cache miss/unavailable response. Exact-ID/domain searches on 2026-11-29 returned no indexed hit. Therefore the Palomar registry's entry-level metadata was not directly inspected; the above description of its contents is attributed to the merged PR text, not independently confirmed against the record page.
- Exact web queries used on 2026-11-29: `site:github.com/google-deepmind/formal-conjectures "104040" A086766`; `site:github.com/google-deepmind/formal-conjectures/pull/8408 A086766 104040`; `A086766 104040 1040401 factorization`; `A086766 conjecture2 formal conjectures issue 4568`; `"The conjecture in OEIS A086766 is false" sweety439`; `"If m is a positive integer and a(10^m)" "A086766"`; `"104040" "A086766" Firoozbakht`; `site:archive.ph/zao2Y "104040"`; `"PALOMAR-2026-11-27-000028"`; `site:palomar-registry.org/entry.html PALOMAR 000028`; `Palomar registry 104040 750760 OEIS`. The first two queries found PR #8408; OEIS and forum queries found the prior 2015/2022 records; direct Palomar searches were inconclusive as noted above.
- N/A, explicitly: A086766 is a sequence question, not a Rudin-style arithmetic-progression problem. No relevant MathOverflow or underlying paper is cited by its upstream OEIS source. The sequence's OEIS record and its own comments are the primary mathematical source trail. Exact MathOverflow query `A086766 OEIS concatenated primes site:mathoverflow.net` and broader `MathOverflow A086766 concatenation prime conjecture` returned no relevant result. This is a bounded search, not a proof that no such discussion exists.

### Four-source-type search log (2026-11-29)

- **OEIS:** opened https://oeis.org/A086766 and https://oeis.org/A086766/internal after search query `site:oeis.org/A086766 A086766 conjecture 2 repeated concatenating n prime`. Hit: Farideh Firoozbakht's exact conjecture and the explicit note that it is not true; Hasler's warning for the older “no term zero” assertion.
- **arXiv:** queried `site:arxiv.org A086766 prime concatenation`; no relevant paper found. The upstream OEIS entry cites no paper; this is a bounded miss.
- **MathOverflow:** queried `site:mathoverflow.net A086766`; no relevant thread found; bounded miss, not a proof of absence.
- **Public tracking:** queried `site:github.com/google-deepmind/formal-conjectures/pull/8408 A086766 104040` and opened https://github.com/google-deepmind/formal-conjectures/pull/8408. Hit: merged PR #8408 with both witnesses, both identities, Palomar identifier and check summary. Direct Palomar entry retrieval/search was attempted separately but unavailable/inconclusive, as detailed above.
- N/A, explicitly: A086766 is a sequence question, not a Rudin-style arithmetic-progression problem. No relevant MathOverflow or underlying paper is cited by its upstream OEIS source. The sequence's OEIS record and its own comments are the primary source trail. A search for an A086766-specific MathOverflow paper/thread did not identify one; absence from this search is not evidence of nonexistence.

## Receipts and independence

- Upstream checkout HEAD read as `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`; working tree reported clean during inspection.
- Raw Git blob SHA-256 at that commit for `FormalConjectures/OEIS/86766.lean`: `6d83877171fc32c8250da639615d6ae91deaf3bb25505c73530edcb3db7b5199`.
- Raw target SHA-256 and portable material SHA-256 are both `dea6b241f7bdaea1ccfadfe8defcde6b1f7cda26868bf9ef6369dd700ef3e58a` for `attempts/OeisA86766_conjecture2/OEISA086766Counterexample.lean`.
- Native receipt: `state/referee-kernel/OeisA86766_conjecture2.json`, receipt SHA-256 `eb647bfb11748d7cdebcf937b2cb383286af702dad2e0e92686f00359a706138`; material identity `0a1cba37a919942fe12a9b8f621b8dcbda7d9d460ff554713f4e72bbfffb2c92`; transcript SHA-256 `14e9764b0d099d0ae17438cbd040b8f81f90e4aa3c48c4320445ff7760d81aec`.
- Production verifier command `python engine/referee_kernel.py --root . verify --attempt OeisA86766_conjecture2` returned `OeisA86766.conjecture2 negation 5178 reports`. The material identity recomputed from current files matches the archived identity. The receipt source anchor is `7c2eff1633c536a42bf216e6928f07fef2ce99a87c62f7e64f235990c79c6f06`; the pinned source's raw blob SHA above is separately checked.
- I inspected the exact upstream source, local target proof, target algebra, live material hashes, and v2 receipt/transcript. I did not rely on the local REPORT.md verdict or run Lean.
