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

import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
AI-generated formalization sprint, 2026-11-29.

Source: `FormalConjectures/Wikipedia/CarmichaelTotient.lean`, specifically
`CarmichaelTotient.CarmichaelTotientFor`, the odd-input lemma
`carmichealTotientFor_odd`, and the open declaration `charmichaelTotient`.

This standalone file proves a necessary condition for a counterexample to the
original universally quantified conjecture: every positive counterexample is
divisible by four. It does not prove the original open declaration.
-/

namespace CarmichaelSprint

open Nat

/-- Natural number `n` for which there exists an `m ≠ n` with `φ(m) = φ(n)`. -/
def CarmichaelTotientFor (n : ℕ) : Prop := ∃ m : ℕ, m ≠ n ∧ φ m = φ n

/-- The original open target in `FormalConjectures/Wikipedia/CarmichaelTotient.lean`.
The implicit binder, positivity hypothesis, and `CarmichaelTotientFor` target match
the upstream declaration `charmichaelTotient`. -/
def Original : Prop := ∀ ⦃n : ℕ⦄, 0 < n → CarmichaelTotientFor n

/-- Each odd input has the same totient as twice itself. -/
theorem carmichaelTotientFor_odd {n : ℕ} (hn : Odd n) :
    CarmichaelTotientFor n := by
  refine ⟨2 * n, ?_, ?_⟩
  · exact (Nat.ne_of_lt (lt_two_mul_self (Odd.pos hn))).symm
  · rw [Nat.totient_mul (Nat.coprime_two_left.mpr hn), Nat.totient_two, one_mul]

/-- A number twice an odd number has a distinct totient preimage: its odd half. -/
theorem carmichaelTotientFor_twice_odd {m : ℕ} (hm : Odd m) :
    CarmichaelTotientFor (2 * m) := by
  refine ⟨m, ?_, ?_⟩
  · exact Nat.ne_of_lt (lt_two_mul_self (Odd.pos hm))
  · rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]

/-- Any positive input that lacks a distinct totient preimage is divisible by four. -/
theorem counterexample_divisible_by_four {n : ℕ} (_hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 4 ∣ n := by
  have hnotOdd : ¬ Odd n := by
    intro hodd
    exact hbad (carmichaelTotientFor_odd hodd)
  have hmod : n % 4 ≠ 2 := by
    intro hmod
    have hmOdd : Odd (n / 2) := by
      refine ⟨n / 4, ?_⟩
      omega
    have hnEq : n = 2 * (n / 2) := by omega
    apply hbad
    rw [hnEq]
    exact carmichaelTotientFor_twice_odd hmOdd
  have hmod2 : n % 2 = 0 := by
    have hnotOne : n % 2 ≠ 1 := by
      intro h
      exact hnotOdd (Nat.odd_iff.mpr h)
    have hlt2 : n % 2 < 2 := Nat.mod_lt _ (by omega)
    omega
  have hmodmod : (n % 4) % 2 = n % 2 :=
    Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 4)
  apply Nat.dvd_of_mod_eq_zero
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by omega)
  omega

/-- Two times an even base and three times the same base have equal
totients whenever the base is prime to three. -/
theorem two_three_exchange {m : ℕ} (he : 2 ∣ m) (ht : ¬ 3 ∣ m) :
    φ (2 * m) = φ (3 * m) := by
  rw [totient_mul_of_prime_of_dvd prime_two he,
    totient_mul_of_prime_of_not_dvd prime_three ht]

/-- A positive counterexample must contain both 4 and 9 as divisors. -/
theorem counterexample_divisible_by_thirty_six {n : ℕ} (hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 36 ∣ n := by
  have h4 := counterexample_divisible_by_four hn hbad
  have h3 : 3 ∣ n := by
    by_contra ht
    obtain ⟨k, rfl⟩ := h4
    apply hbad
    refine ⟨3 * (2 * k), by omega, ?_⟩
    have h := two_three_exchange (m := 2 * k) (by omega) (by omega)
    simpa [← Nat.mul_assoc] using h.symm
  obtain ⟨k, rfl⟩ := h3
  by_contra h36
  apply hbad
  exact ⟨2 * k, by omega, two_three_exchange (by omega) (by omega)⟩

/- The next prime-square constraints are the classical Carmichael–Klee conditions.
See Ford, The distribution of totients, §7.3. -/



/-- Multiplying a multiple of 6 by 6 multiplies its totient by 6. -/
lemma totient_six_mul_of_six_dvd {k : ℕ} (hk : 6 ∣ k) :
    φ (6 * k) = 6 * φ k := by
  have h2 : 2 ∣ k := Nat.dvd_trans (by norm_num : 2 ∣ 6) hk
  have h3 : 3 ∣ k := Nat.dvd_trans (by norm_num : 3 ∣ 6) hk
  have h2' : 2 ∣ 3 * k := dvd_mul_of_dvd_right h2 3
  calc
    φ (6 * k) = φ (2 * (3 * k)) := by congr 1; ring
    _ = 2 * φ (3 * k) :=
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 2) h2'
    _ = 2 * (3 * φ k) := by
      rw [Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3) h3]
    _ = 6 * φ k := by ring

/-- A positive counterexample to Carmichael's totient conjecture is divisible by 49,
assuming the already formalized divisibility by 36. -/
theorem counterexample_divisible_by_49 {n : ℕ} (hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 49 ∣ n := by
  have h36 := counterexample_divisible_by_thirty_six hn hbad
  have h6 : 6 ∣ n := Nat.dvd_trans (by norm_num : 6 ∣ 36) h36
  by_contra h49
  by_cases h7 : 7 ∣ n
  · obtain ⟨k, hn_eq⟩ := h7
    have hkpos : 0 < k := by omega
    have hnot7k : ¬ 7 ∣ k := by
      intro hk
      apply h49
      obtain ⟨j, hj⟩ := hk
      refine ⟨j, ?_⟩
      rw [hn_eq, hj]
      ring
    have h6prod : 6 ∣ 7 * k := by simpa [hn_eq] using h6
    have h6k : 6 ∣ k :=
      ((by norm_num : Nat.Coprime 6 7).dvd_mul_left).mp h6prod
    have hphi7 : φ (7 * k) = 6 * φ k := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) hnot7k]
    have hphi6 := totient_six_mul_of_six_dvd h6k
    apply hbad
    refine ⟨6 * k, ?_, ?_⟩
    · intro heq
      rw [hn_eq] at heq
      omega
    · rw [hn_eq]
      exact hphi6.trans hphi7.symm
  · obtain ⟨k, hn_eq⟩ := h6
    have h6k : 6 ∣ k := by
      obtain ⟨j, hj⟩ := h36
      refine ⟨j, ?_⟩
      rw [hn_eq] at hj
      omega
    have hnot7k : ¬ 7 ∣ k := by
      intro hk
      apply h7
      rw [hn_eq]
      exact dvd_mul_of_dvd_right hk 6
    have hkpos : 0 < k := by omega
    have hphi6 := totient_six_mul_of_six_dvd h6k
    have hphi7 : φ (7 * k) = 6 * φ k := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) hnot7k]
    apply hbad
    refine ⟨7 * k, ?_, ?_⟩
    · intro heq
      rw [hn_eq] at heq
      omega
    · rw [hn_eq]
      exact hphi7.trans hphi6.symm

/-- Combine the coprime divisibilities by 36 and 49. -/
theorem counterexample_divisible_by_1764 {n : ℕ} (hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 1764 ∣ n := by
  have h36 := counterexample_divisible_by_thirty_six hn hbad
  have h49 := counterexample_divisible_by_49 hn hbad
  have hproduct : 36 * 49 ∣ n :=
    (by norm_num : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h49
  norm_num at hproduct
  exact hproduct

/-- Multiplying a multiple of 42 by 42 multiplies its totient by 42. -/
lemma totient_fortytwo_mul_of_fortytwo_dvd {k : ℕ} (hk : 42 ∣ k) :
    φ (42 * k) = 42 * φ k := by
  have h2 : 2 ∣ k := Nat.dvd_trans (by norm_num : 2 ∣ 42) hk
  have h3 : 3 ∣ k := Nat.dvd_trans (by norm_num : 3 ∣ 42) hk
  have h7 : 7 ∣ k := Nat.dvd_trans (by norm_num : 7 ∣ 42) hk
  have h2' : 2 ∣ 3 * (7 * k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2 7) 3
  have h3' : 3 ∣ 7 * k := dvd_mul_of_dvd_right h3 7
  calc
    φ (42 * k) = φ (2 * (3 * (7 * k))) := by congr 1; ring
    _ = 2 * φ (3 * (7 * k)) :=
      Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 2) h2'
    _ = 2 * (3 * φ (7 * k)) := by
      rw [Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 3) h3']
    _ = 2 * (3 * (7 * φ k)) := by
      rw [Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 7) h7]
    _ = 42 * φ k := by ring

/-- Repeating the p-1 replacement argument with p=43 yields 43 squared. -/
theorem counterexample_divisible_by_43_sq {n : ℕ} (hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 1849 ∣ n := by
  have h1764 := counterexample_divisible_by_1764 hn hbad
  have h42 : 42 ∣ n := Nat.dvd_trans (by norm_num : 42 ∣ 1764) h1764
  by_contra h1849
  by_cases h43 : 43 ∣ n
  · obtain ⟨k, hn_eq⟩ := h43
    have hnot43k : ¬ 43 ∣ k := by
      intro hk
      apply h1849
      obtain ⟨j, hj⟩ := hk
      refine ⟨j, ?_⟩
      rw [hn_eq, hj]
      ring
    have h42prod : 42 ∣ 43 * k := by simpa [hn_eq] using h42
    have h42k : 42 ∣ k :=
      ((by norm_num : Nat.Coprime 42 43).dvd_mul_left).mp h42prod
    have hphi43 : φ (43 * k) = 42 * φ k := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 43) hnot43k]
    have hphi42 := totient_fortytwo_mul_of_fortytwo_dvd h42k
    apply hbad
    refine ⟨42 * k, ?_, ?_⟩
    · intro heq
      rw [hn_eq] at heq
      omega
    · rw [hn_eq]
      exact hphi42.trans hphi43.symm
  · obtain ⟨k, hn_eq⟩ := h42
    have h42k : 42 ∣ k := by
      obtain ⟨j, hj⟩ := h1764
      refine ⟨j, ?_⟩
      rw [hn_eq] at hj
      omega
    have hnot43k : ¬ 43 ∣ k := by
      intro hk
      apply h43
      rw [hn_eq]
      exact dvd_mul_of_dvd_right hk 42
    have hphi42 := totient_fortytwo_mul_of_fortytwo_dvd h42k
    have hphi43 : φ (43 * k) = 42 * φ k := by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 43) hnot43k]
    apply hbad
    refine ⟨43 * k, ?_, ?_⟩
    · intro heq
      rw [hn_eq] at heq
      omega
    · rw [hn_eq]
      exact hphi43.trans hphi42.symm

/-- Combining the coprime square factors 36, 49, and 43². -/
theorem counterexample_divisible_by_3261636 {n : ℕ} (hn : 0 < n)
    (hbad : ¬ CarmichaelTotientFor n) : 3261636 ∣ n := by
  have h1764 := counterexample_divisible_by_1764 hn hbad
  have h1849 := counterexample_divisible_by_43_sq hn hbad
  have hproduct : 1764 * 1849 ∣ n :=
    (by norm_num : Nat.Coprime 1764 1849).mul_dvd_of_dvd_of_dvd h1764 h1849
  norm_num at hproduct
  exact hproduct


end CarmichaelSprint
