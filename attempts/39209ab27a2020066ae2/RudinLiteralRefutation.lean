/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

The three definition bodies below are exact copies from the pinned
Formal Conjectures source, which is Apache-2.0 licensed. The counterexample
was reported by Terry-cyx in Formal Conjectures issue #4568. The Lean proof
below is an independent reconstruction of its elementary argument; it does not
import the upstream theorem or copy the issue-comment certificate.

Licensed under the Apache License, Version 2.0. You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0
-/

import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic


namespace RudinLiteralRefutation

/- These three declarations copy the exact source bodies at the pinned revision.
   They are kept local so the claim manifest can lock each same-file dependency. -/
noncomputable abbrev Q (N q a : ℕ) : ℕ := {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard

def IsNontrivial (q a : ℕ) : Prop :=
  1 ≤ q ∧ 1 ≤ a ∧ Nat.Coprime q a ∧ (q, a) ≠ (1, 1)

noncomputable def Qmax (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}

def Original : Prop :=
  ∀ (N : ℕ), 6 ≤ N → ∀ (q a : ℕ),
    IsNontrivial q a → Q N q a = Qmax N → q = 24

def countQ (N q a : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => IsSquare (q * n + a)).card

lemma Q_eq_countQ (N q a : ℕ) : Q N q a = countQ N q a := by
  classical
  have hs : {n : ℕ | n < N ∧ IsSquare (q * n + a)} =
      (↑((Finset.range N).filter fun n => IsSquare (q * n + a)) : Set ℕ) := by
    ext n
    simp
  rw [Q, hs, Set.ncard_coe_finset]
  rfl

lemma Q_le_N (N q a : ℕ) : Q N q a ≤ N := by
  rw [Q_eq_countQ]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

lemma admissible_counts_bdd (N : ℕ) :
    BddAbove {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m} := by
  refine ⟨N, ?_⟩
  rintro m ⟨q, a, _, rfl⟩
  exact Q_le_N N q a

lemma Qmax_attained (N : ℕ) :
    ∃ q a, IsNontrivial q a ∧ Q N q a = Qmax N := by
  exact Nat.sSup_mem
    (s := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m})
    ⟨Q N 24 1, 24, 1, by
      refine ⟨by norm_num, by norm_num, by decide, by decide⟩, rfl⟩
    (admissible_counts_bdd N)

lemma Q_le_Qmax (N q a : ℕ) (hqa : IsNontrivial q a) :
    Q N q a ≤ Qmax N := by
  exact le_csSup (admissible_counts_bdd N) ⟨q, a, hqa, rfl⟩

lemma square_gap_twentyfour (x : ℕ) (hx : IsSquare x)
    (hy : IsSquare (x + 24)) : x ≤ 25 := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, hs⟩ := hy
  have hrs : r < s := by nlinarith
  have hgap : r + 2 ≤ s := by
    by_contra h
    have heq : s = r + 1 := by omega
    subst s
    have heq : 2 * r = 23 := by nlinarith
    omega
  have hb : r ≤ 5 := by nlinarith
  nlinarith

lemma step24_count_le_four (a : ℕ) (ha : 1 ≤ a) : Q 6 24 a ≤ 4 := by
  by_cases h : a ≤ 25
  · interval_cases a <;> rw [Q_eq_countQ] <;> decide +kernel
  · let S := (Finset.range 6).filter fun i => IsSquare (24 * i + a)
    have hmaps : Set.MapsTo (fun i : ℕ => i / 2) S (Finset.range 3) := by
      intro i hi
      change i ∈ S at hi
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i / 2 ∈ Finset.range 3
      exact Finset.mem_range.mpr (by omega)
    have hinj : (S : Set ℕ).InjOn (fun i => i / 2) := by
      intro i hi j hj hij
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      change i / 2 = j / 2 at hij
      by_contra hne
      have hnext : i + 1 = j ∨ j + 1 = i := by omega
      rcases hnext with hnext | hnext
      · have hsquare := square_gap_twentyfour (24 * i + a) hi.2 (by
          have h' := hj.2
          rw [← hnext] at h'
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h')
        omega
      · have hsquare := square_gap_twentyfour (24 * j + a) hj.2 (by
          have h' := hi.2
          rw [← hnext] at h'
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h')
        omega
    have hcard : S.card ≤ 3 :=
      Finset.card_le_card_of_injOn (fun i : ℕ => i / 2) hmaps hinj
    have hq : Q 6 24 a = S.card := by
      rw [Q_eq_countQ]
      rfl
    rw [hq]
    omega

theorem not_unique_at_six :
    ¬ (∀ q a, IsNontrivial q a → Q 6 q a = Qmax 6 → q = 24) := by
  intro huniq
  obtain ⟨q, a, hqa, hmax⟩ := Qmax_attained 6
  have hq := huniq q a hqa hmax
  subst q
  have hu : Qmax 6 ≤ 4 := by
    rw [← hmax]
    exact step24_count_le_four a hqa.2.1
  have hc : Q 6 120 49 = 4 := by
    rw [Q_eq_countQ]
    decide +kernel
  have hn : IsNontrivial 120 49 := by
    unfold IsNontrivial
    decide +kernel
  have hl : 4 ≤ Qmax 6 := by
    rw [← hc]
    exact Q_le_Qmax 6 120 49 hn
  have hm : Qmax 6 = 4 := le_antisymm hu hl
  have h := huniq 120 49 hn (hc.trans hm.symm)
  norm_num at h

theorem disproved : ¬ Original := by
  intro h
  apply not_unique_at_six
  intro q a hqa hmax
  exact h 6 (by norm_num) q a hqa hmax

end RudinLiteralRefutation
