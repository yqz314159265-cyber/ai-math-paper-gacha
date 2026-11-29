# Independent hostile review: VCDimConvex `two_two_R3`

**Reviewer:** Codex desktop subagent, GPT-6; independent referee, not an author of the target proof.  
**Review date:** 2026-11-29.  
**Proof involvement:** None. I did not solve, prepare, repair, or run Lean on this proof.  
**Scope:** `VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3` only.

## Four verdicts

**Decision / grade:** **Accept — Known-Formalized.** The fresh native v2 receipt verifies the candidate at the exact pinned revision and material identity. This is a third-party proof port; prior art limits novelty only and is not a correctness veto.

### `formalization_fidelity` — MATCH

The native v2 receipt confirms the exact target and pinned revision `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`. Its `source_anchor_sha256` `143ff08319d8510c3d389de6b832539189d7124ddfd0cbd2355940a6564432dd` hashes the declaration anchor (source begin text plus statement); the material template `source_sha256` `7d607f778215d74a7590a89b3e97ad753f82772c25cf441daefebec709bf2aa6` hashes the whole upstream Git blob. They authenticate different objects. The exact theorem says every convex `C ⊆ ℝ³` has additive `VC₂` dimension at most 2. The pinned source labels it research-open. No mismatch.

### `anti_vacuity` — PASS

Static inspection shows the local theorem reduces the multiplicatively generated group definition through the additive translation to the 3-by-3 additive shattering grid. The proof explicitly handles rank drops and zero coordinates: nonzero cross products are obtained by ruling out planar 2-by-3 shattering, then an injective linear map normalizes both grids; ordering, shear, and scaling reduce to the paraboloid contradiction. Degenerate zero/parallel cases are addressed in `cross3_ne_zero_of_shatters`, `not_shatters_2x3_plane`, and `shear_and_scale_contradiction`. The central native v2 run replayed the full build successfully; this referee independently verified the archived receipt and transcript, but did not run Lean.

### `prior_art` — KNOWN-FORMALIZED; THIRD-PARTY PORT

The local report attributes the mathematical proof to n1ghtr1der365's proof source at commit `afc12be8c8e26a0de28483ed12fec85e119f46ba`; it says the proof bodies are retained while imports/namespacing/provenance were adapted. This is a port of third-party Lean, not an independent re-proof. Prior art is not itself a defect or veto. The upstream Formal Conjectures PR #8446 merged metadata while the target theorem body remained `sorry`.

### `kernel_reproducibility` — PASS

The canonical native v2 receipt has SHA-256 `ee1c5f5101b181ab8994feef2f7d8d43d2ba4d8c4dd9a7b47da94f7bd25e4f80`, material identity `c738fea79af1abcdb85fa76882c4d93c4be73e5acc4222c9c9246ac82f7e0cbc`, target polarity `same/solved`, and `lake_build_exit: 0`. `python engine/referee_kernel.py verify --attempt VCDimConvex_two_two_R3` returned the exact theorem with 5,178 reports. The full transcript `state/audits/2026-11-29-flagship-round1.txt` records 292 Lean files and 5,149 module-owned theorem constants. Its target line is `'VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3' depends on axioms: [propext, Classical.choice, Quot.sound]`. The receipt verifier checked the transcript, declaration anchor, target polarity, and material identity. This referee did not run Lean. No statement-bug veto is warranted.

## Proof signatures and provenance

- Exact target: `VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3 {C : Set ℝ³} (hC : Convex ℝ C) : HasAddVCNDimAtMost C 2 2`.
- Main proof chain: `ShattersGrid.not_shatters_3x3_r3` → `shear_and_scale_contradiction` → `scale_paraboloid_contradiction` → `paraboloid_contradiction`; the target converts the additive-VC witness into `ShattersGrid` and invokes the contradiction.
- Source proof: [author repository at pinned proof commit](https://github.com/n1ghtr1der365/vcdim-convex-r3/blob/afc12be8c8e26a0de28483ed12fec85e119f46ba/VCDimConvexR3.lean).
- Source claim / PR: [pinned upstream target file](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/Other/VCDimConvex.lean), [Formal Conjectures PR #8446](https://github.com/google-deepmind/formal-conjectures/pull/8446), [Palomar record linked by the card](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000053).
- Local evidence: `attempts/VCDimConvex_two_two_R3/VCDimConvexR3.lean`, `attempts/VCDimConvex_two_two_R3/REPORT.md`, `state/audits/2026-11-29-v1.txt`, `state/audits/2026-11-29-greedy-permutation.txt`, and `state/audits/2026-11-29-native-inventory.txt`.

For an independent mathematical formulation of the relevant notion, Terry and Wolf define group-subset `VC₂` by the exact shattering condition `a_i + b_j + c_S ∈ A` iff `(i,j) ∈ S` in [arXiv:2611.01101v1, §2.1, Definition 2.5](https://arxiv.org/abs/2611.01101). This supports the additive shattering meaning used here; it does not state or prove the specific convex subset of `ℝ³` upper bound, which remains the open target in the pinned source.

## Prior-art search record

Search date: 2026-11-29. Queries included:

- `"hasAddVCNDimAtMost_two_two_of_convex_r3"`
- `"VC_n dimension" "convex" "n+1"`
- `site:mathoverflow.net additive VC dimension convex sets`
- `site:arxiv.org additive VC dimension convex sets`
- `"PALOMAR-2026-11-27-000053" VCDim`
- `"VCDimConvexR3" Palomar`

The broad arXiv and MathOverflow searches returned no result identifying this exact bound. This is a bounded search result, not proof of absence. The exact proof-repository commit and linked Formal Conjectures PR are direct positive prior-art evidence, so the classification does not depend on a negative literature search. Search result links: [exact theorem search](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/VCDimConvex.lean), [Trough statement tracker](https://trough.jackmccarthy.org/roadmap/formal-conjectures/other/index.html), [Cairn Commons tracker](https://cairn-commons.com/problems/vc-dim-convex).

Negative-search endpoints: [arXiv query for the exact theorem name](https://export.arxiv.org/api/query?search_query=all%3AhasAddVCNDimAtMost_two_two_of_convex_r3), [MathOverflow query for the exact theorem name](https://mathoverflow.net/search?q=%22hasAddVCNDimAtMost_two_two_of_convex_r3%22).

## Veto boundary

I reserve a veto for a statement mismatch or concrete mathematical defect. Neither was found. The central fresh native replay is archived and independently receipt-verified; this referee did not personally launch Lean.

