# Independent hostile review: OEIS A331631

**Reviewer:** Codex desktop subagent, GPT-6; independent referee, not an author of the target proof.  
**Review date:** 2026-11-29.  
**Proof involvement:** None. I did not solve, prepare, repair, or run Lean on this proof.  
**Scope:** `OeisA331631.conjecture` only.

## Four verdicts

**Decision / grade:** **Accept — Known-Formalized.** The fresh native v2 receipt verifies the candidate at the exact pinned revision and material identity. This is a third-party proof port; prior art limits novelty only and is not a correctness veto.

### `formalization_fidelity` — MATCH

The native v2 receipt confirms the exact target and pinned revision `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`. Its `source_anchor_sha256` `4c02da1c7db3d5f61447eca73d74cfe3059dad960f7c26404faf431c3155d57b` hashes the declaration anchor (source begin text plus statement); the material template `source_sha256` `1a8b340384ab1fad30b86ad03aaa42f208f7b0ddb34a808a6c09ebf92248e5c5` hashes the whole upstream Git blob. They authenticate different objects. The exact telescope asserts that a sequence satisfying `FollowsRule` is injective and covers the positive naturals. The native receipt also verifies exact-copy matches for `ContainsSeed`, `FollowsRule`, `LeastMissingBefore`, `MissingBefore`, and `StopsAt`. No mismatch.

### `anti_vacuity` — PASS

OEIS says to adjoin the least missing positive seed and its successive multiples by 3 until a term contains the seed as a decimal substring, then repeat. The Lean `StopsAt` requires a positive first successful exponent; `FollowsRule` enforces the least missing positive seed at each explicit boundary and includes every power through that first stop. `Nat.digits` is little-endian, but reversing both the seed digits and value digits preserves the infix relation under reversal; thus this does not change whether the usual forward decimal seed string is a substring. The index convention (OEIS starts at 1; witness sequence at 0) does not alter the permutation claim. No zero-seed or nonexistent-stop loophole was found: positivity is explicit and stop existence is proved for every positive seed. The central native v2 run replayed the full build successfully; this referee independently verified the archived receipt and transcript, but did not run Lean.

### `prior_art` — KNOWN-FORMALIZED; THIRD-PARTY PORT

The card report explicitly says it reuses Chris Wiseman (`wiseguy325`)'s public proof at Formal Conjectures commit `1be242fff54d176a1b0d586233e0fbd4469179c1`, whose generic modules cover greedy blocks and digits of natural powers. Thus this card is a port/replay of third-party Lean, not an independent re-proof. Separately, Left to Solve had already recorded an exact proof of this theorem on 2026-11-27 (PR #851); its page says multiple proofs were submitted. Prior art is not a correctness veto. The LTS assertion that this was known in mathematical literature is uncited and remains unverified; OEIS still labels the permutation assertion conjectural.

### `kernel_reproducibility` — PASS

The canonical native v2 receipt has SHA-256 `f28017e96fb473a594026e09f897f2f5348e288d3c189d81411ae4a84738a7ed`, material identity `0873950d579f5848f09016f723f7d2cfcab8198b7abe49f476679d9865ae8365`, target polarity `same/solved`, and `lake_build_exit: 0`. `python engine/referee_kernel.py verify --attempt 494e9b866bc6c96a405c` returned the exact theorem with 5,178 reports. The full transcript `state/audits/2026-11-29-flagship-round1.txt` records 292 Lean files and 5,149 module-owned theorem constants. Its target line is `'OeisA331631.conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]`. The receipt verifier checked the transcript, declaration anchor, target polarity, exact-copy source dependencies, and material identity. This referee did not run Lean. No statement-bug veto is warranted.

## Proof signatures and provenance

- Exact target: `OeisA331631.conjecture : ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧ ∀ k > 0, ∃ n, a n = k`.
- Supporting definitions: `ContainsSeed := (Nat.digits 10 seed).IsInfix (Nat.digits 10 value)`; `StopsAt` encodes the least positive successful exponent; `LeastMissingBefore` encodes the next seed.
- Main signature chain: `Nat.irrational_log_div_log_of_pow_ne` → `Nat.exists_digits_isSuffix_mul_pow` → `Nat.exists_greedyGeometricBlock_perm` → `OeisA331631.conjecture`.
- Upstream pinned claim: [Formal Conjectures source at exact revision](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/OEIS/331631.lean).
- Primary sequence source, including comments: [OEIS A331631](https://oeis.org/A331631). Its current text says the sequence is conjectured to be a permutation; author Eric Angelini and Carole Dubois, Jan. 23, 2020.
- Prior Lean formalization: [Left to Solve exact problem record](https://lefttosolve.com/p/OeisA331631.conjecture), [prior proof PR #851](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/851).
- Ported third-party source identified by the local report: [Chris Wiseman's Formal Conjectures commit](https://github.com/google-deepmind/formal-conjectures/commit/1be242fff54d176a1b0d586233e0fbd4469179c1).
- Other tracking: [Cairn Commons number-theory index](https://cairn-commons.com/fields/number-theory/page/7) still lists the item as open/no claims in its captured index; [Trough Formal Conjectures index](https://trough.jackmccarthy.org/roadmap/formal-conjectures/oeis/part-17/index.html) labels the upstream item open and without proof. These trackers are snapshots and do not override the pinned source or the exact earlier LTS formalization.
- Local evidence: `attempts/494e9b866bc6c96a405c/A331631Permutation.lean`, `A331631DigitsPowers.lean`, `A331631GreedyBlock.lean`, `REPORT.md`, `verify.py`, `state/audits/2026-11-29-greedy-permutation.txt`, `state/audits/2026-11-29-greedy-owned-theorems.txt`, and `state/audits/2026-11-29-native-inventory.txt`.

## Literature search log and negative scope

Search date: 2026-11-29. Queries:

- `"A331631" OEIS` and `site:oeis.org/A331631 "COMMENTS" permutation`
- `"A331631" "permutation" proof` and `"A331631" "irrational"`
- `"OeisA331631.conjecture" Lean proof`
- `site:arxiv.org "A331631"`
- `site:mathoverflow.net "A331631"`
- `"Tripling until the seed's digits reappear" proof`

OEIS search returns the primary entry: its comments repeat that the permutation property is conjectured; there is no paper/reference section supporting a pre-existing published proof in the returned entry. The targeted arXiv and MathOverflow searches returned no matching item. This does not establish that no such publication exists. Tracking-site prior formalization is direct positive evidence and sufficient for `Known-Formalized`.

Negative-search endpoints: [arXiv query for A331631](https://export.arxiv.org/api/query?search_query=all%3AA331631), [MathOverflow search for A331631](https://mathoverflow.net/search?q=%22A331631%22). These searches cover the exact sequence identifier and the query phrases above; they do not rule out literature that omits the identifier or describes the result differently.

## Veto boundary

I reserve a veto for a precise source mismatch or rule bug. Neither was found. The central fresh native replay is archived and independently receipt-verified; this referee did not personally launch Lean.

