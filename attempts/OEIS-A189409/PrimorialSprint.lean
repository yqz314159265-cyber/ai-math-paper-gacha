/-
Copyright 2026 The Formal Conjectures Authors.
Upstream definitions distributed under the Apache License, Version 2.0.
See LICENSE. The counterexample at index nine was reported by l4rp7.
-/
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace Nat

noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

end Nat

namespace OeisA189409

noncomputable def a (n : ℕ) : ℕ :=
  (Nat.kthPrimorial n) ^ 2 + 1

def Original : Prop := ∀ n : ℕ, Squarefree (a n)

theorem primorial_nine : Nat.kthPrimorial 9 = 223092870 := by
  have h5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (show Nat.Prime 13 by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (show Nat.Prime 17 by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (show Nat.Prime 19 by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (show Nat.Prime 23 by decide)
  norm_num [Nat.kthPrimorial, Finset.prod_range_succ, h5, h6, h7, h8]

theorem square_divisor : 29 * 29 ∣ a 9 := by
  exact ⟨59180057841661, by norm_num [a, primorial_nine]⟩

theorem disproved : ¬ Original := by
  intro all_squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp (all_squarefree 9) 29 (by decide) square_divisor

end OeisA189409
