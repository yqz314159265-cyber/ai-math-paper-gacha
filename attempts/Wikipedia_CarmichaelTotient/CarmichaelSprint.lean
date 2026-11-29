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

end CarmichaelSprint
