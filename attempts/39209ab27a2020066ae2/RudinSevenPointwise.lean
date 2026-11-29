/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Standalone N=7 pointwise refutation draft. RudinLiteralRefutation contains the
source-matched definitions and shared square-gap/Qmax lemmas.
-/

import RudinLiteralRefutation
import Mathlib.Tactic

open RudinLiteralRefutation

namespace RudinSevenPointwise

/-- The first seven terms of every progression with common difference 24
contain at most four squares. -/
lemma step24_count_le_four_seven (a : ℕ) (ha : 1 ≤ a) : Q 7 24 a ≤ 4 := by
  by_cases h : a ≤ 25
  · interval_cases a <;> rw [Q_eq_countQ] <;> decide +kernel
  · let S := (Finset.range 7).filter fun i => IsSquare (24 * i + a)
    have hmaps : Set.MapsTo (fun i : ℕ => i / 2) S (Finset.range 4) := by
      intro i hi
      change i ∈ S at hi
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i / 2 ∈ Finset.range 4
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
    have hcard : S.card ≤ 4 :=
      (Finset.card_le_card_of_injOn (fun i : ℕ => i / 2) hmaps hinj).trans_eq
        (Finset.card_range 4)
    have hq : Q 7 24 a = S.card := by
      rw [Q_eq_countQ]
      rfl
    rw [hq]
    exact hcard

theorem not_unique_at_seven :
    ¬ (∀ q a, IsNontrivial q a → Q 7 q a = Qmax 7 → q = 24) := by
  intro huniq
  obtain ⟨q, a, hqa, hmax⟩ := Qmax_attained 7
  have hq := huniq q a hqa hmax
  subst q
  have hu : Qmax 7 ≤ 4 := by
    rw [← hmax]
    exact step24_count_le_four_seven a hqa.2.1
  have hc : Q 7 120 49 = 4 := by
    rw [Q_eq_countQ]
    decide +kernel
  have hn : IsNontrivial 120 49 := by
    unfold IsNontrivial
    decide +kernel
  have hl : 4 ≤ Qmax 7 := by
    rw [← hc]
    exact Q_le_Qmax 7 120 49 hn
  have hm : Qmax 7 = 4 := le_antisymm hu hl
  have h := huniq 120 49 hn (hc.trans hm.symm)
  norm_num at h

end RudinSevenPointwise
