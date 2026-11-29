/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Tanner Clary.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Author of the proof: Tanner Clary. The definition `a` and the statements of `conjecture_1`
and `conjecture_2` are copied verbatim from `FormalConjectures/OEIS/212334.lean`
(The Formal Conjectures Authors).
-/
/- Adapted to Lean 4.33.1 from Tanner Clary, revision a44dee67cab478f440f3162e0a4bedce73b1b918. Selected prime-level proof and its local dependencies. -/
import A212334Source
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

namespace OeisA212334

private def termZ (n k : ℕ) : ℤ :=
  (n.choose k : ℤ) * ((n - 1).choose k : ℤ) * ((n + k - 1).choose k : ℤ) ^ 2

private lemma choose_succ_succ_mul (m k : ℕ) :
    (m + 1).choose (k + 1) * (k + 1) = m.choose k * (m + 1) := by
  rcases lt_or_ge m k with hlt | hle
  · simp [Nat.choose_eq_zero_of_lt (by omega : m + 1 < k + 1), Nat.choose_eq_zero_of_lt hlt]
  · rw [Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq, ← mul_add]
    congr 1; omega

private lemma factorial_pow_four_mul_termZ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((k.factorial : ℤ) ^ 4) * termZ n k =
      (n : ℤ) ^ 3 * ((n : ℤ) - (k : ℤ)) *
        ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) ^ 2 - (j : ℤ) ^ 2) ^ 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp only [zero_add, Nat.factorial_one, Finset.Ico_self, Finset.prod_empty,
        mul_one, termZ, Nat.choose_one_right, Nat.add_sub_cancel]
      rw [Int.ofNat_sub hkn]; ring
    · have hk_le : k ≤ n := Nat.le_of_succ_le hkn
      have ih_val := ih hk_pos hk_le
      have hc1 : ((n.choose (k + 1) : ℤ)) * (k + 1 : ℤ) = (n.choose k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
        have hZ : ((n.choose (k + 1) * (k + 1) : ℕ) : ℤ) = ((n.choose k * (n - k) : ℕ) : ℤ) :=
          congrArg Nat.cast (Nat.choose_succ_right_eq n k)
        push_cast at hZ; rw [Int.ofNat_sub hk_le] at hZ; exact hZ
      have hc2 : (((n - 1).choose (k + 1) : ℤ)) * (k + 1 : ℤ) =
          ((n - 1).choose k : ℤ) * ((n : ℤ) - 1 - (k : ℤ)) := by
        have hZ : ((((n - 1).choose (k + 1) * (k + 1)) : ℕ) : ℤ) =
            ((((n - 1).choose k * (n - 1 - k)) : ℕ) : ℤ) :=
          congrArg Nat.cast (Nat.choose_succ_right_eq (n - 1) k)
        push_cast at hZ
        rw [Int.ofNat_sub (by omega : k ≤ n - 1), Int.ofNat_sub (by omega : 1 ≤ n)] at hZ
        exact hZ
      have hc3 : (((n + k).choose (k + 1) : ℤ)) * (k + 1 : ℤ) =
          ((n + k - 1).choose k : ℤ) * ((n : ℤ) + (k : ℤ)) := by
        have hnk1 : n + k = (n + k - 1) + 1 := by omega
        have h : (n + k).choose (k + 1) * (k + 1) = (n + k - 1).choose k * (n + k) := by
          conv_lhs => rw [hnk1]
          rw [choose_succ_succ_mul (n + k - 1) k, ← hnk1]
        exact_mod_cast h
      have hfac : (((k + 1).factorial : ℤ) ^ 4) * termZ n (k + 1) =
          (((k + 1 : ℤ) ^ 4 * termZ n (k + 1))) * ((k.factorial : ℤ) ^ 4) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep : ((k + 1 : ℤ) ^ 4) * termZ n (k + 1) =
          termZ n k * ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - 1 - (k : ℤ)) * ((n : ℤ) + (k : ℤ)) ^ 2 := by
        unfold termZ
        rw [show n + (k + 1) - 1 = n + k by omega]
        calc ((k + 1 : ℤ) ^ 4) * ((n.choose (k + 1) : ℤ) * ((n - 1).choose (k + 1) : ℤ) *
                ((n + k).choose (k + 1) : ℤ) ^ 2)
            = ((n.choose (k + 1) : ℤ) * (k + 1 : ℤ)) *
                (((n - 1).choose (k + 1) : ℤ) * (k + 1 : ℤ)) *
                (((n + k).choose (k + 1) : ℤ) * (k + 1 : ℤ)) ^ 2 := by ring
          _ = ((n.choose k : ℤ) * ((n : ℤ) - (k : ℤ))) *
                (((n - 1).choose k : ℤ) * ((n : ℤ) - 1 - (k : ℤ))) *
                (((n + k - 1).choose k : ℤ) * ((n : ℤ) + (k : ℤ))) ^ 2 := by rw [hc1, hc2, hc3]
          _ = _ := by ring
      rw [hfac, hstep, Finset.prod_Ico_succ_top hk_pos]
      calc termZ n k * ((n : ℤ) - (k : ℤ)) * ((n : ℤ) - 1 - (k : ℤ)) *
              ((n : ℤ) + (k : ℤ)) ^ 2 * ((k.factorial : ℤ) ^ 4)
          = (((k.factorial : ℤ) ^ 4) * termZ n k) *
              (((n : ℤ) - (k : ℤ)) * ((n : ℤ) - 1 - (k : ℤ)) * ((n : ℤ) + (k : ℤ)) ^ 2) := by ring
        _ = ((n : ℤ) ^ 3 * ((n : ℤ) - (k : ℤ)) *
              ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) ^ 2 - (j : ℤ) ^ 2) ^ 2) *
              (((n : ℤ) - (k : ℤ)) * ((n : ℤ) - 1 - (k : ℤ)) * ((n : ℤ) + (k : ℤ)) ^ 2) := by
            rw [ih_val]
        _ = (n : ℤ) ^ 3 * ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) *
              ((∏ j ∈ Finset.Ico 1 k, ((n : ℤ) ^ 2 - (j : ℤ) ^ 2) ^ 2) *
                ((n : ℤ) ^ 2 - (k : ℤ) ^ 2) ^ 2) := by
            push_cast; ring

private lemma coprime_factorial_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    Nat.Coprime k.factorial p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    refine Nat.Coprime.mul_left ?_ (ih (by omega))
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)).symm

private lemma sum_inv_pow_zmod_eq_zero {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : 1 ≤ m)
    (hnotdvd : ¬ (p ∣ 2 ^ m - 1)) :
    ∑ u ∈ Finset.Ico 1 p, ((u : ZMod p)⁻¹) ^ m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h_eq_univ : ∑ u ∈ Finset.Ico 1 p, ((u : ZMod p)⁻¹) ^ m =
      ∑ x : ZMod p, (x⁻¹) ^ m := by
    have hbij : ∑ u ∈ Finset.range p, ((u : ZMod p)⁻¹) ^ m = ∑ x : ZMod p, (x⁻¹) ^ m := by
      refine Finset.sum_bij (fun u _ => (u : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_
        (fun _ _ => rfl)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have h1 := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      · intro x _
        exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    rw [← hbij]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [Nat.ne_of_gt hm]
  rw [h_eq_univ]
  set S : ZMod p := ∑ x : ZMod p, (x⁻¹) ^ m
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have hscale : S = ((2 : ZMod p)⁻¹ ^ m) * S := by
    have hreindex : ∑ x : ZMod p, (((2 : ZMod p) * x)⁻¹) ^ m = S := by
      dsimp [S]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2ne)
        (fun x => (((2 : ZMod p) * x)⁻¹) ^ m) (fun y => (y⁻¹) ^ m) (fun _ => rfl)
    conv_lhs => rw [← hreindex]
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_inv_rev, mul_pow, mul_comm]
  have hmul : ((2 : ZMod p) ^ m - 1) * S = 0 := by
    have h1 : (2 : ZMod p) ^ m * S = S := by
      conv_lhs => rw [hscale]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow, one_mul]
    linear_combination h1
  have hcoeff_ne : ((2 : ZMod p) ^ m - 1) ≠ 0 := by
    intro h0
    apply hnotdvd
    have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hcast : (((2 ^ m - 1 : ℕ) : ZMod p)) = 0 := by
      rw [Nat.cast_sub h1pow]
      simpa using h0
    exact (ZMod.natCast_eq_zero_iff (2 ^ m - 1) p).mp hcast
  exact (mul_eq_zero.mp hmul).resolve_left hcoeff_ne

private lemma val_inv_cast_eq_inv {M d k : ℕ} [NeZero M] (hdM : d ∣ M) (hcop : k.Coprime M) :
    ((((k : ZMod M)⁻¹).val : ZMod d)) = (k : ZMod d)⁻¹ := by
  have hcop_d : k.Coprime d := hcop.coprime_dvd_right hdM
  have hunit_d : IsUnit (k : ZMod d) := (ZMod.isUnit_iff_coprime k d).mpr hcop_d
  apply hunit_d.mul_left_cancel
  have hmulM : (k : ZMod M) * (((k : ZMod M)⁻¹).val : ZMod M) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one k hcop
  let f : ZMod M →+* ZMod d := ZMod.castHom hdM (ZMod d)
  have hf := congrArg f hmulM
  simp only [map_mul, map_natCast, map_one] at hf
  rw [hf, ZMod.coe_mul_inv_eq_one k hcop_d]

theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    a p % (p ^ 5) = 1 := by
  rcases eq_or_lt_of_le hp5 with rfl | hp6
  · decide
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp_eq6 : p = 6 := by omega
    subst hp_eq6
    exact absurd hp (by decide)
  set M := p ^ 5
  have hM_gt1 : 1 < M := one_lt_pow₀ (by omega : 1 < p) (by decide : 5 ≠ 0)
  have : NeZero M := ⟨by omega⟩
  have hp5_zero : (p : ZMod M) ^ 5 = 0 := by
    calc (p : ZMod M) ^ 5 = ((p ^ 5 : ℕ) : ZMod M) := by norm_cast
      _ = 0 := ZMod.natCast_self M
  have hterm_mod : ∀ k ∈ Finset.Ico 1 p,
      (termZ p k : ZMod M) =
        (p : ZMod M) ^ 4 * ((k : ZMod M)⁻¹) ^ 4 -
          (p : ZMod M) ^ 3 * ((k : ZMod M)⁻¹) ^ 3 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hid := congrArg (Int.cast : ℤ → ZMod M)
      (factorial_pow_four_mul_termZ hk.1 (Nat.le_of_lt hk.2))
    push_cast at hid
    have hprod_red : ∀ m : ℕ, 1 ≤ m →
        (p : ZMod M) ^ 3 * ∏ j ∈ Finset.Ico 1 m, ((p : ZMod M) ^ 2 - (j : ZMod M) ^ 2) ^ 2 =
          (p : ZMod M) ^ 3 * (((m - 1).factorial : ZMod M) ^ 4) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · simp
        · rw [Finset.prod_Ico_succ_top hm_pos, ← mul_assoc, ihm hm_pos]
          have hstep_m : (p : ZMod M) ^ 3 * ((p : ZMod M) ^ 2 - (m : ZMod M) ^ 2) ^ 2 =
              (p : ZMod M) ^ 3 * (m : ZMod M) ^ 4 := by
            have hdiff : (p : ZMod M) ^ 3 * ((p : ZMod M) ^ 2 - (m : ZMod M) ^ 2) ^ 2 -
                (p : ZMod M) ^ 3 * (m : ZMod M) ^ 4 =
                (p : ZMod M) ^ 5 * ((p : ZMod M) ^ 2 - 2 * (m : ZMod M) ^ 2) := by ring
            rw [hp5_zero, zero_mul, sub_eq_zero] at hdiff
            exact hdiff
          have hfac_m : (m.factorial : ZMod M) = (m : ZMod M) * ((m - 1).factorial : ZMod M) := by
            rcases m with _ | m'
            · omega
            · simp [Nat.factorial_succ]
          calc (p : ZMod M) ^ 3 * (((m - 1).factorial : ZMod M) ^ 4) *
                  ((p : ZMod M) ^ 2 - (m : ZMod M) ^ 2) ^ 2
              = (((m - 1).factorial : ZMod M) ^ 4) *
                  ((p : ZMod M) ^ 3 * ((p : ZMod M) ^ 2 - (m : ZMod M) ^ 2) ^ 2) := by ring
            _ = (((m - 1).factorial : ZMod M) ^ 4) * ((p : ZMod M) ^ 3 * (m : ZMod M) ^ 4) := by
                rw [hstep_m]
            _ = (p : ZMod M) ^ 3 * (((m : ZMod M) * ((m - 1).factorial : ZMod M)) ^ 4) := by ring
            _ = (p : ZMod M) ^ 3 * ((m.factorial : ZMod M) ^ 4) := by rw [← hfac_m]
    have hid2 : ((k.factorial : ZMod M) ^ 4) * (termZ p k : ZMod M) =
        ((p : ZMod M) - (k : ZMod M)) *
          ((p : ZMod M) ^ 3 * (((k - 1).factorial : ZMod M) ^ 4)) := by
      calc ((k.factorial : ZMod M) ^ 4) * (termZ p k : ZMod M)
          = ((p : ZMod M) - (k : ZMod M)) *
              ((p : ZMod M) ^ 3 * ∏ j ∈ Finset.Ico 1 k, ((p : ZMod M) ^ 2 - (j : ZMod M) ^ 2) ^ 2) := by
            rw [hid]; ring
        _ = _ := by rw [hprod_red k hk.1]
    have hcop_k : k.Coprime M :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 5
    have hcop_fac : k.factorial.Coprime M := (coprime_factorial_of_lt hp hk.2).pow_right 5
    have hk_inv : (k : ZMod M) * (k : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one k hcop_k
    have hunit_fac4 : IsUnit ((k.factorial : ZMod M) ^ 4) :=
      ((ZMod.isUnit_iff_coprime k.factorial M).mpr hcop_fac).pow 4
    apply hunit_fac4.mul_left_cancel
    have hk_fac_split : (k.factorial : ZMod M) = (k : ZMod M) * ((k - 1).factorial : ZMod M) := by
      rcases k with _ | k'
      · omega
      · simp [Nat.factorial_succ]
    rw [hid2, hk_fac_split]
    calc ((p : ZMod M) - (k : ZMod M)) * ((p : ZMod M) ^ 3 * (((k - 1).factorial : ZMod M) ^ 4))
        = (((k - 1).factorial : ZMod M) ^ 4) * ((p : ZMod M) ^ 4 * 1 ^ 4 -
            (p : ZMod M) ^ 3 * 1 ^ 3 * (k : ZMod M)) := by ring
      _ = (((k - 1).factorial : ZMod M) ^ 4) *
            ((p : ZMod M) ^ 4 * ((k : ZMod M) * (k : ZMod M)⁻¹) ^ 4 -
              (p : ZMod M) ^ 3 * ((k : ZMod M) * (k : ZMod M)⁻¹) ^ 3 * (k : ZMod M)) := by
          rw [hk_inv]
      _ = ((k : ZMod M) * ((k - 1).factorial : ZMod M)) ^ 4 *
            ((p : ZMod M) ^ 4 * ((k : ZMod M)⁻¹) ^ 4 -
              (p : ZMod M) ^ 3 * ((k : ZMod M)⁻¹) ^ 3) := by ring
  have hsum4_zero : (p : ZMod M) ^ 4 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 4 = 0 := by
    let S4_nat : ℕ := ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹).val ^ 4
    have hS4_cast : (S4_nat : ZMod M) = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 4 := by
      dsimp [S4_nat]; push_cast
      refine Finset.sum_congr rfl fun k _ => by rw [ZMod.natCast_zmod_val]
    have hS4_mod_p : (S4_nat : ZMod p) = 0 := by
      dsimp [S4_nat]; push_cast
      have hcongr : ∑ k ∈ Finset.Ico 1 p, ((((k : ZMod M)⁻¹).val : ZMod p)) ^ 4 =
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hcop_k : k.Coprime M :=
          ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 5
        rw [val_inv_cast_eq_inv (dvd_pow_self p (by decide : 5 ≠ 0)) hcop_k]
      rw [hcongr]
      apply sum_inv_pow_zmod_eq_zero hp (by omega) (by decide)
      intro hdvd
      have hle : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
      exact (by decide : ∀ n : ℕ, 7 ≤ n → n ≤ 15 → ¬ (n.Prime ∧ n ∣ 15)) p hp7 hle ⟨hp, hdvd⟩
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff S4_nat p).mp hS4_mod_p
    rw [← hS4_cast, hq]
    push_cast
    calc (p : ZMod M) ^ 4 * ((p : ZMod M) * (q : ZMod M))
        = (p : ZMod M) ^ 5 * (q : ZMod M) := by ring
      _ = 0 := by rw [hp5_zero, zero_mul]
  have hsum3_zero : (p : ZMod M) ^ 3 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 3 = 0 := by
    set S3 : ZMod M := (p : ZMod M) ^ 3 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 3
    have hrefl : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 3 =
        ∑ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ZMod M)⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        rw [show p - (p - k) = k by omega]
    have hpair : ∀ k ∈ Finset.Ico 1 p,
        (p : ZMod M) ^ 3 * (((k : ZMod M)⁻¹) ^ 3 + (((p - k : ℕ) : ZMod M)⁻¹) ^ 3) =
          -3 * ((p : ZMod M) ^ 4 * ((k : ZMod M)⁻¹) ^ 4) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      set u : ZMod M := (k : ZMod M)⁻¹
      set v : ZMod M := ((p - k : ℕ) : ZMod M)⁻¹
      have hcop_k : k.Coprime M :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 5
      have hcop_pk : (p - k).Coprime M :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 5
      have hku : (k : ZMod M) * u = 1 := ZMod.coe_mul_inv_eq_one k hcop_k
      have hpkv : ((p : ZMod M) - (k : ZMod M)) * v = 1 := by
        have h : (((p - k : ℕ) : ZMod M)) * v = 1 := ZMod.coe_mul_inv_eq_one (p - k) hcop_pk
        rwa [Nat.cast_sub (Nat.le_of_lt hk.2)] at h
      have hp4_rel : (p : ZMod M) ^ 4 * v = -((p : ZMod M) ^ 4 * u) := by
        have h1 : (p : ZMod M) ^ 4 * (((p : ZMod M) - (k : ZMod M)) * v) = (p : ZMod M) ^ 4 := by
          rw [hpkv, mul_one]
        have h2 : (p : ZMod M) ^ 4 * ((k : ZMod M) * v) = -(p : ZMod M) ^ 4 := by
          have hexp : (p : ZMod M) ^ 4 * (((p : ZMod M) - (k : ZMod M)) * v) +
              (p : ZMod M) ^ 4 * ((k : ZMod M) * v) = (p : ZMod M) ^ 5 * v := by ring
          rw [h1, hp5_zero, zero_mul] at hexp
          linear_combination hexp
        calc (p : ZMod M) ^ 4 * v
            = ((k : ZMod M) * u) * ((p : ZMod M) ^ 4 * v) := by rw [hku, one_mul]
          _ = u * ((p : ZMod M) ^ 4 * ((k : ZMod M) * v)) := by ring
          _ = u * (-(p : ZMod M) ^ 4) := by rw [h2]
          _ = -((p : ZMod M) ^ 4 * u) := by ring
      have hp3_sum : (p : ZMod M) ^ 3 * ((k : ZMod M) ^ 3 + ((p : ZMod M) - (k : ZMod M)) ^ 3) =
          3 * (p : ZMod M) ^ 4 * (k : ZMod M) ^ 2 := by
        have hexp : (p : ZMod M) ^ 3 * ((k : ZMod M) ^ 3 + ((p : ZMod M) - (k : ZMod M)) ^ 3) -
            3 * (p : ZMod M) ^ 4 * (k : ZMod M) ^ 2 =
            (p : ZMod M) ^ 5 * ((p : ZMod M) - 3 * (k : ZMod M)) := by ring
        rw [hp5_zero, zero_mul, sub_eq_zero] at hexp
        exact hexp
      calc (p : ZMod M) ^ 3 * (u ^ 3 + v ^ 3)
          = (p : ZMod M) ^ 3 * ((((p : ZMod M) - (k : ZMod M)) * v) ^ 3 * u ^ 3 +
              ((k : ZMod M) * u) ^ 3 * v ^ 3) := by rw [hpkv, hku]; ring
        _ = ((p : ZMod M) ^ 3 * ((k : ZMod M) ^ 3 + ((p : ZMod M) - (k : ZMod M)) ^ 3)) *
              (u ^ 3 * v ^ 3) := by ring
        _ = (3 * (p : ZMod M) ^ 4 * (k : ZMod M) ^ 2) * (u ^ 3 * v ^ 3) := by rw [hp3_sum]
        _ = 3 * ((k : ZMod M) * u) ^ 2 * u * ((p : ZMod M) ^ 4 * v) * v ^ 2 := by ring
        _ = 3 * 1 ^ 2 * u * (-((p : ZMod M) ^ 4 * u)) * v ^ 2 := by rw [hku, hp4_rel]
        _ = -3 * u ^ 2 * ((p : ZMod M) ^ 4 * v) * v := by ring
        _ = -3 * u ^ 2 * (-((p : ZMod M) ^ 4 * u)) * v := by rw [hp4_rel]
        _ = 3 * u ^ 3 * ((p : ZMod M) ^ 4 * v) := by ring
        _ = 3 * u ^ 3 * (-((p : ZMod M) ^ 4 * u)) := by rw [hp4_rel]
        _ = -3 * ((p : ZMod M) ^ 4 * u ^ 4) := by ring
    have h2S3 : (2 : ZMod M) * S3 = 0 := by
      calc (2 : ZMod M) * S3
          = (p : ZMod M) ^ 3 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 3 +
              (p : ZMod M) ^ 3 * ∑ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ZMod M)⁻¹) ^ 3 := by
            dsimp [S3]; rw [← hrefl]; ring
        _ = ∑ k ∈ Finset.Ico 1 p,
              (p : ZMod M) ^ 3 * (((k : ZMod M)⁻¹) ^ 3 + (((p - k : ℕ) : ZMod M)⁻¹) ^ 3) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k ∈ Finset.Ico 1 p, (-3 * ((p : ZMod M) ^ 4 * ((k : ZMod M)⁻¹) ^ 4)) :=
            Finset.sum_congr rfl hpair
        _ = -3 * ((p : ZMod M) ^ 4 * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod M)⁻¹) ^ 4) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = 0 := by rw [hsum4_zero, mul_zero]
    have hcop2 : (2 : ℕ).Coprime M :=
      ((hp.coprime_iff_not_dvd.mpr (by intro hd; have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_right 5
    have hunit2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2
    exact hunit2.mul_left_cancel (h2S3.trans (mul_zero (2 : ZMod M)).symm)
  have hap_cast : (a p : ZMod M) = 1 := by
    unfold a
    rw [if_neg (by omega : p ≠ 0)]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    push_cast
    have h0 : (p.choose 0 : ZMod M) * ((p - 1).choose 0 : ZMod M) * ((p + 0 - 1).choose 0 : ZMod M) ^ 2 = 1 := by
      simp
    rw [h0]
    have htail : ∑ x ∈ Finset.Ico 1 p,
        (p.choose x : ZMod M) * ((p - 1).choose x : ZMod M) * ((p + x - 1).choose x : ZMod M) ^ 2 = 0 := by
      have heq : ∑ x ∈ Finset.Ico 1 p,
          (p.choose x : ZMod M) * ((p - 1).choose x : ZMod M) * ((p + x - 1).choose x : ZMod M) ^ 2 =
          ∑ x ∈ Finset.Ico 1 p, (termZ p x : ZMod M) := by
        refine Finset.sum_congr rfl fun x _ => by unfold termZ; push_cast; rfl
      rw [heq, Finset.sum_congr rfl hterm_mod, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum4_zero, hsum3_zero, sub_self]
    rw [htail, add_zero]
  have hap_cast' : ((a p : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by simpa using hap_cast
  have hmod := (ZMod.natCast_eq_natCast_iff' (a p) 1 M).mp hap_cast'
  rwa [Nat.mod_eq_of_lt hM_gt1] at hmod

end OeisA212334
