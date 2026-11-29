/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

Elementary exponent obstructions for the Pierpont candidate sequence.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace PierpontPrime

def IsPierpontPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b : ℕ, p = 2 ^ a * 3 ^ b + 1

def Original : Prop :=
  Set.Infinite {p : ℕ | IsPierpontPrime p}

end PierpontPrime

namespace PierpontExponentObstruction

def pierpontCandidate (a b : ℕ) : ℕ := 2 ^ a * 3 ^ b + 1

lemma composite_of_common_odd_divisor (a b d : ℕ)
    (hp : (pierpontCandidate a b).Prime)
    (hab : 0 < a + b) (hd : 1 < d) (hodd : Odd d)
    (hda : d ∣ a) (hdb : d ∣ b) : False := by
  obtain ⟨u, hu⟩ := hda
  obtain ⟨v, hv⟩ := hdb
  let x := 2 ^ u * 3 ^ v
  have huv : 0 < u ∨ 0 < v := by
    by_cases hu0 : u = 0
    · right
      have hv0 : v ≠ 0 := by
        intro hv0
        rw [hu, hv, hu0, hv0] at hab
        simp at hab
      exact Nat.pos_of_ne_zero hv0
    · exact Or.inl (Nat.pos_of_ne_zero hu0)
  have hpow : x ^ d = 2 ^ a * 3 ^ b := by
    calc
      x ^ d = 2 ^ (u * d) * 3 ^ (v * d) := by
        dsimp [x]
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = 2 ^ (d * u) * 3 ^ (d * v) := by
        rw [Nat.mul_comm u d, Nat.mul_comm v d]
      _ = 2 ^ a * 3 ^ b := by rw [← hu, ← hv]
  have hx : 2 ≤ x := by
    rcases huv with huPos | hvPos
    · have h2 : 2 ≤ 2 ^ u := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 1 ≤ 3 ^ v := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      dsimp [x]
      nlinarith
    · have h2 : 1 ≤ 2 ^ u := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      have h3 : 3 ≤ 3 ^ v := by
        calc
          3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp [x]
      nlinarith
  have hd2 : 2 ≤ d := by omega
  have hxp : x < x ^ d := by
    have hx2 : x < x ^ 2 := by nlinarith
    have hpowle : x ^ 2 ≤ x ^ d := Nat.pow_le_pow_right (by omega) hd2
    exact lt_of_lt_of_le hx2 hpowle
  have hfactor : pierpontCandidate a b = x ^ d + 1 := by
    unfold pierpontCandidate
    rw [← hpow]
  have hdiv : x + 1 ∣ pierpontCandidate a b := by
    rw [hfactor]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow x 1
  have hsmall : x + 1 < pierpontCandidate a b := by rw [hfactor]; omega
  rcases hp.eq_one_or_self_of_dvd (x + 1) hdiv with hone | hself
  · omega
  · rw [hfactor] at hself
    omega

lemma no_odd_prime_divisor_pow_two (n : ℕ) (hn : 0 < n)
    (hno : ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ n) : ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨n.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro p hp hpn
  by_contra h
  exact hno p hp (hp.odd_of_ne_two h) hpn

theorem exponent_gcd_is_pow_two (a b : ℕ)
    (hnotBothZero : a ≠ 0 ∨ b ≠ 0)
    (hp : (pierpontCandidate a b).Prime) :
    ∃ k : ℕ, Nat.gcd a b = 2 ^ k := by
  have hgpos : 0 < Nat.gcd a b := by
    rcases hnotBothZero with ha | hb
    · exact Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
    · rw [Nat.gcd_comm]
      exact Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hb)
  have hno : ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ Nat.gcd a b := by
    intro p hpodd hodd hdiv
    have hpa : p ∣ a := dvd_trans hdiv (Nat.gcd_dvd_left a b)
    have hpb : p ∣ b := dvd_trans hdiv (Nat.gcd_dvd_right a b)
    have hab : 0 < a + b := by
      rcases hnotBothZero with ha | hb <;> omega
    exact composite_of_common_odd_divisor a b p hp hab hpodd.one_lt hodd hpa hpb
  exact no_odd_prime_divisor_pow_two (Nat.gcd a b) hgpos hno

theorem zero_second_exponent_implies_power_two (a : ℕ) (ha : 0 < a)
    (hp : (pierpontCandidate a 0).Prime) : ∃ k : ℕ, a = 2 ^ k := by
  simpa using exponent_gcd_is_pow_two a 0 (Or.inl ha.ne') hp

theorem zero_first_exponent_positive_second_composite (b : ℕ) (hb : 0 < b) :
    ¬ (pierpontCandidate 0 b).Prime := by
  intro hp
  have hOdd : Odd (3 ^ b) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  have hEven : Even (3 ^ b + 1) := hOdd.add_one
  have hval : pierpontCandidate 0 b = 3 ^ b + 1 := by simp [pierpontCandidate]
  rcases hp.eq_two_or_odd' with htwo | hodd
  · have hpow : 3 ≤ 3 ^ b := by
      calc
        3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hval] at htwo
    omega
  · exact (Nat.not_odd_iff_even.mpr (by simpa [hval] using hEven)) hodd

/-- Dropping the isolated prime 2 allows the common exponent to be restricted
to powers of two in the infinitude question. -/
theorem infinite_iff_reduced_exponents :
    PierpontPrime.Original ↔
      {p : ℕ | p.Prime ∧ ∃ a b k : ℕ, p = pierpontCandidate a b ∧ Nat.gcd a b = 2 ^ k}.Infinite := by
  constructor
  · intro h
    change {p : ℕ | PierpontPrime.IsPierpontPrime p}.Infinite at h
    apply (h.sdiff (Set.finite_singleton 2)).mono
    rintro p ⟨⟨hp, a, b, heq⟩, htwo⟩
    have hpos : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hz
      apply htwo
      simpa [hz.1, hz.2] using heq
    have hc : p = pierpontCandidate a b := heq
    obtain ⟨k, hk⟩ := exponent_gcd_is_pow_two a b hpos (hc ▸ hp)
    exact ⟨hp, a, b, k, hc, hk⟩
  · intro h
    apply h.mono
    rintro p ⟨hp, a, b, _, heq, _⟩
    exact ⟨hp, a, b, heq⟩

end PierpontExponentObstruction
