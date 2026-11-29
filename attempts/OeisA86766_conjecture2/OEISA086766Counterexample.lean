/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

AI reconstruction of the published counterexample for OEIS A086766 conjecture 2.
Witness and factorization: Formal Conjectures PR 8408 (Palomar entry 2026-11-27-000028).
This file mirrors the locked upstream definition and states the original
universal proposition explicitly, then refutes it at n = 104040.
-/
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace OeisA86766Counterexample

open Finset

/- Exact local mirror of the locked upstream definition `OeisA86766.a`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let ℓ : ℕ := (Nat.digits 10 n).length
    let M : ℕ := 10 ^ ℓ
    let repCatVal (r : ℕ) : ℕ := n * ∑ i ∈ Finset.range r, M ^ i
    let primeCandidate (r : ℕ) : ℕ := repCatVal r * 10 + 1
    sInf {r : ℕ | 0 < r ∧ (primeCandidate r).Prime}

def Original : Prop :=
  ∀ n : ℕ, 0 < n → (∀ m : ℕ, n ≠ 10 ^ m) → a n ≠ 0

def repSum (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, (10 ^ 6) ^ i
def candidate (r : ℕ) : ℕ := 1040400 * repSum r + 1
def t (r : ℕ) : ℕ := 10 ^ (3 * r)
def u (r : ℕ) : ℕ := 10 ^ (3 * (r - 1))
def leftFactor (r : ℕ) : ℕ := 1020 * t r - 201
def rightFactor (r : ℕ) : ℕ := 1020 * t r + 201

lemma repSum_geom (r : ℕ) : repSum r * 999999 + 1 = t r * t r := by
  have h := geom_sum_mul_add (999999 : ℕ) r
  have he : (999999 : ℕ) + 1 = 1000000 := by norm_num
  rw [he] at h
  calc
    repSum r * 999999 + 1 = 1000000 ^ r := by simpa [repSum] using h
    _ = (10 ^ 6) ^ r := by norm_num
    _ = 10 ^ (6 * r) := by rw [← pow_mul]
    _ = t r * t r := by
      unfold t
      rw [← pow_add]
      congr 1
      omega

lemma t_eq_u (r : ℕ) (hr : 0 < r) : t r = 1000 * u r := by
  have he : 3 * r = 3 * (r - 1) + 3 := by omega
  simp only [t, u, he, pow_add]
  norm_num
  ring

lemma one_le_u (r : ℕ) : 1 ≤ u r := by
  unfold u
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

lemma t_lower (r : ℕ) (hr : 0 < r) : 1000 ≤ t r := by
  unfold t
  calc
    1000 = 10 ^ 3 := by norm_num
    _ ≤ 10 ^ (3 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma candidate_product_identity (r : ℕ) :
    999999 * candidate r = leftFactor r * rightFactor r := by
  have ht : 1 ≤ t r := by
    unfold t
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hsub : 201 ≤ 1020 * t r := by omega
  have hL : (leftFactor r : ℤ) = 1020 * (t r : ℤ) - 201 := by
    unfold leftFactor
    rw [Nat.cast_sub hsub]
    norm_num
  have hR : (rightFactor r : ℤ) = 1020 * (t r : ℤ) + 201 := by
    simp [rightFactor]
  have hprodZ : (leftFactor r : ℤ) * (rightFactor r : ℤ) + 40401 =
      1040400 * (t r : ℤ) * (t r : ℤ) := by
    rw [hL, hR]
    ring
  have hprod : leftFactor r * rightFactor r + 40401 =
      1040400 * t r * t r := by exact_mod_cast hprodZ
  have hc : 999999 * candidate r + 40401 = 1040400 * t r * t r := by
    rw [candidate]
    calc
      999999 * (1040400 * repSum r + 1) + 40401 =
          1040400 * (repSum r * 999999 + 1) := by ring
      _ = 1040400 * (t r * t r) := by rw [repSum_geom]
      _ = 1040400 * t r * t r := (Nat.mul_assoc _ _ _).symm
  exact Nat.add_right_cancel (hc.trans hprod.symm)

lemma rightFactor_eq (r : ℕ) (hr : 0 < r) :
    rightFactor r = 1020000 * u r + 201 := by
  rw [rightFactor, t_eq_u r hr]
  ring

lemma repSum_lower (r : ℕ) (hr : 0 < r) : u r * u r ≤ repSum r := by
  have hpow : u r * u r = (10 ^ 6) ^ (r - 1) := by
    unfold u
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  rw [hpow]
  unfold repSum
  apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
  simp
  omega

lemma candidate_lower (r : ℕ) (hr : 0 < r) :
    1040400 * (u r * u r) + 1 ≤ candidate r := by
  have hs := repSum_lower r hr
  rw [candidate]
  nlinarith

lemma factors_below_candidate (r : ℕ) (hr : 0 < r) :
    leftFactor r < candidate r ∧ rightFactor r < candidate r := by
  have hu := one_le_u r
  have husq : u r ≤ u r * u r := by
    simpa [one_mul] using Nat.mul_le_mul_left (u r) hu
  have hlow := candidate_lower r hr
  have hR := rightFactor_eq r hr
  have hRlt : rightFactor r < 1040400 * (u r * u r) + 1 := by
    rw [hR]
    nlinarith
  have hRight : rightFactor r < candidate r := lt_of_lt_of_le hRlt hlow
  have hLlt : leftFactor r < rightFactor r := by
    unfold leftFactor rightFactor
    omega
  exact ⟨hLlt.trans hRight, hRight⟩

lemma candidate_not_prime (r : ℕ) (hr : 0 < r) : ¬ (candidate r).Prime := by
  intro hp
  have hfac := factors_below_candidate r hr
  have hLp : 0 < leftFactor r := by
    unfold leftFactor
    have ht := t_lower r hr
    omega
  have hRp : 0 < rightFactor r := by
    unfold rightFactor
    omega
  have hdvd : candidate r ∣ leftFactor r * rightFactor r := by
    rw [← candidate_product_identity r]
    exact ⟨999999, by ring⟩
  rcases hp.dvd_mul.mp hdvd with hL | hR
  · have := Nat.le_of_dvd hLp hL
    omega
  · have := Nat.le_of_dvd hRp hR
    omega

lemma candidate_set_empty :
    {r : ℕ | 0 < r ∧ (candidate r).Prime} = ∅ := by
  ext r
  constructor
  · rintro ⟨hr, hp⟩
    exact False.elim (candidate_not_prime r hr hp)
  · simp

theorem a_104040_zero : a 104040 = 0 := by
  have hdigits : (Nat.digits 10 104040).length = 6 := by decide
  have hset :
      {r : ℕ | 0 < r ∧
        ((104040 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10 104040).length) ^ i) * 10 + 1).Prime}
      = ∅ := by
    rw [hdigits]
    have heq :
        {r : ℕ | 0 < r ∧
          ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime} =
        {r : ℕ | 0 < r ∧ (candidate r).Prime} := by
      ext r
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hr, hp⟩
        exact ⟨hr, by
          convert hp using 1
          unfold candidate repSum
          ring⟩
      · rintro ⟨hr, hp⟩
        exact ⟨hr, by
          convert hp using 1
          unfold candidate repSum
          ring⟩
    rw [heq, candidate_set_empty]
  rw [a, if_neg (by norm_num : 104040 ≠ 0)]
  rw [hdigits]
  change sInf {r : ℕ | 0 < r ∧
    ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime} = 0
  rw [hdigits] at hset
  rw [hset]
  exact Nat.sInf_empty

theorem n_not_power_ten : ∀ m : ℕ, 104040 ≠ 10 ^ m := by
  intro m hm
  have h3dvd : 3 ∣ 104040 := ⟨34680, by norm_num⟩
  have h3pow : 3 ∣ 10 ^ m := by simpa [hm] using h3dvd
  have h3 : 3 ∣ 10 := Nat.prime_three.dvd_of_dvd_pow h3pow
  norm_num at h3

theorem conjecture2_universal_false :
    ¬ Original := by
  intro h
  have hpositive : 0 < 104040 := by norm_num
  have hnonpower := n_not_power_ten
  have hne := h 104040 hpositive hnonpower
  exact hne a_104040_zero

end OeisA86766Counterexample
