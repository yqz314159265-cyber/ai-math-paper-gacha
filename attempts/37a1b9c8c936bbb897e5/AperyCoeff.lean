/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

open Polynomial

namespace OeisA5258

noncomputable def aperyPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℚ) * X ^ k

def Original : Prop := ∀ (n : ℕ), 1 ≤ n → Irreducible (aperyPoly n)

end OeisA5258

namespace AperyCoeffStudy

/-- The integer coefficient of x^k in the n-th Apéry polynomial. -/
def aperyCoeff (n k : ℕ) : ℤ :=
  (((n.choose k) ^ 2 * (n + k).choose k : ℕ) : ℤ)

/-- Integer-coefficient version of the Apéry polynomial. -/
noncomputable def aperyInt (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (aperyCoeff n k) * X ^ k

noncomputable abbrev aperyPoly := OeisA5258.aperyPoly

theorem aperyInt_coeff_of_le (n k : ℕ) (hk : k ≤ n) :
    (aperyInt n).coeff k = (((n.choose k) ^ 2 * (n + k).choose k : ℕ) : ℤ) := by
  unfold aperyInt
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rfl
  · intro i hi hik
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hik)]
  · intro hnot
    exact False.elim (hnot (by simp; omega))

theorem aperyInt_coeff_of_le_as_casts (n k : ℕ) (hk : k ≤ n) :
    (aperyInt n).coeff k = (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) := by
  rw [aperyInt_coeff_of_le n k hk]
  simp only [Nat.cast_mul, Nat.cast_pow]

theorem aperyInt_coeff_of_gt (n k : ℕ) (hk : n < k) :
    (aperyInt n).coeff k = 0 := by
  unfold aperyInt
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hii : i < n + 1 := Finset.mem_range.mp hi
  have hki : k ≠ i := by omega
  rw [Polynomial.coeff_C_mul_X_pow, if_neg hki]

theorem aperyInt_coeff (n k : ℕ) :
    (aperyInt n).coeff k =
      if k ≤ n then (((n.choose k) ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0 := by
  split_ifs with hk
  · exact aperyInt_coeff_of_le n k hk
  · exact aperyInt_coeff_of_gt n k (by omega)

theorem aperyInt_natDegree_le (n : ℕ) : (aperyInt n).natDegree ≤ n := by
  apply (Polynomial.natDegree_le_iff_coeff_eq_zero).2
  intro k hk
  exact aperyInt_coeff_of_gt n k hk

theorem aperyInt_coeff_at_n (n : ℕ) :
    (aperyInt n).coeff n = (Nat.choose (2 * n) n : ℤ) := by
  rw [aperyInt_coeff_of_le n n (le_refl n)]
  simp [Nat.two_mul]

theorem aperyInt_coeff_at_n_ne_zero (n : ℕ) :
    (aperyInt n).coeff n ≠ 0 := by
  rw [aperyInt_coeff_at_n]
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  exact_mod_cast hpos.ne'

theorem aperyInt_natDegree (n : ℕ) : (aperyInt n).natDegree = n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (aperyInt_natDegree_le n)
    (aperyInt_coeff_at_n_ne_zero n)

theorem aperyInt_leadingCoeff (n : ℕ) :
    (aperyInt n).leadingCoeff = (Nat.choose (2 * n) n : ℤ) := by
  rw [← Polynomial.coeff_natDegree, aperyInt_natDegree, aperyInt_coeff_at_n]

theorem aperyInt_constantCoeff (n : ℕ) : (aperyInt n).coeff 0 = 1 := by
  rw [aperyInt_coeff_of_le n 0 (Nat.zero_le n)]
  simp

theorem map_aperyInt (n : ℕ) :
    Polynomial.map (Int.castRingHom ℚ) (aperyInt n) = aperyPoly n := by
  simp [aperyInt, aperyPoly, OeisA5258.aperyPoly, aperyCoeff, Polynomial.map_sum]

end AperyCoeffStudy
