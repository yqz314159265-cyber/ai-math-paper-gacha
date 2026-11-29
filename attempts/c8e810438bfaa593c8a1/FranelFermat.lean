import FranelFresh
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

open Finset Nat

namespace OeisA242174

/-- Below a prime row, every binomial coefficient is a unit modulo that prime. -/
theorem prime_coprime_choose_of_row_lt {p n k : ℕ} (hp : p.Prime)
    (hn : n < p) (hk : k ≤ n) : Nat.Coprime p (n.choose k) :=
  hp.coprime_choose_of_lt hn hk

/-- A positive exponent divisible by `p - 1` sends every nonzero coefficient
in a row below `p` to 1 modulo `p`. -/
theorem choose_pow_modEq_one_of_exp_multiple {p n k r : ℕ} (hp : p.Prime)
    (hn : n < p) (hk : k ≤ n) (_hr : 0 < r) (hdiv : p - 1 ∣ r) :
    n.choose k ^ r ≡ 1 [MOD p] := by
  have hc := prime_coprime_choose_of_row_lt hp hn hk
  obtain ⟨m, hm⟩ := hdiv
  have hfermat : n.choose k ^ (p - 1) ≡ 1 [MOD p] :=
    Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm
  simpa [hm, pow_mul] using hfermat.pow m

/-- If `0 ≤ k ≤ n < p`, each term of the Franel sum is congruent to 1 when
`p - 1` divides the positive exponent. -/
theorem franel_modEq_add_one_of_row_lt {p r n : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hdiv : p - 1 ∣ r) (hn : n < p) :
    franel r n ≡ n + 1 [MOD p] := by
  have hterms : ∀ k ∈ range (n + 1), n.choose k ^ r ≡ 1 [MOD p] := by
    intro k hk
    exact choose_pow_modEq_one_of_exp_multiple hp hn
      (Nat.le_of_lt_succ (mem_range.mp hk)) hr hdiv
  simpa [franel] using (Nat.ModEq.sum hterms)

/-- Every Franel term at an index below `p` is congruent to the row length
when the exponent is a positive multiple of `p - 1`. -/
theorem franel_modEq_add_one_of_exp_multiple {p r n : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hdiv : p - 1 ∣ r) (hn : n < p) :
    franel r n ≡ n + 1 [MOD p] :=
  franel_modEq_add_one_of_row_lt hp hr hdiv hn

/-- Hence `p` is a fresh prime divisor of the Franel term at index `p - 1`. -/
theorem prime_fresh_franel_at_predecessor {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hdiv : p - 1 ∣ r) : FreshPrime r (p - 1) p := by
  have hpPred : p - 1 < p :=
    Nat.sub_lt_of_pos_le (by decide : 0 < 1) hp.one_le
  refine ⟨hp, ?_, ?_⟩
  · have hsum := franel_modEq_add_one_of_exp_multiple hp hr hdiv hpPred
    have hpzero : (p - 1) + 1 ≡ 0 [MOD p] := by
      rw [Nat.sub_add_cancel hp.one_le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
    exact Nat.modEq_zero_iff_dvd.mp (hsum.trans hpzero)
  · intro k hkpos hkn hdivk
    have hkltp : k < p := lt_trans hkn hpPred
    have hsum := franel_modEq_add_one_of_exp_multiple hp hr hdiv hkltp
    have hzero : franel r k ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr hdivk
    have hnextzero := hsum.symm.trans hzero
    have hpk : p ∣ k + 1 := Nat.modEq_zero_iff_dvd.mp hnextzero
    have hle : p ≤ k + 1 := Nat.le_of_dvd (by omega) hpk
    have hklt : k + 1 < p := by omega
    omega

/-- For any exponent congruent to 1 modulo `p - 1`, each power is congruent
to its base modulo `p`. -/
theorem pow_modEq_self_of_exp_modEq_one {p r x : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hrmod : r % (p - 1) = 1) :
    x ^ r ≡ x [MOD p] := by
  by_cases hpx : p ∣ x
  · have hpow : p ∣ x ^ r := dvd_pow hpx hr.ne'
    exact (Nat.modEq_zero_iff_dvd.mpr hpow).trans
      (Nat.modEq_zero_iff_dvd.mpr hpx).symm
  · have hcop : Nat.Coprime x p :=
      (hp.coprime_iff_not_dvd.mpr hpx).symm
    have hfermat : x ^ (p - 1) ≡ 1 [MOD p] :=
      Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have hrep : r = 1 + (p - 1) * (r / (p - 1)) := by
      have h := Nat.mod_add_div r (p - 1)
      omega
    have hpow : x ^ r = x * (x ^ (p - 1)) ^ (r / (p - 1)) := by
      calc
        x ^ r = x ^ (1 + (p - 1) * (r / (p - 1))) :=
          congrArg (fun e : ℕ => x ^ e) hrep
        _ = x * (x ^ (p - 1)) ^ (r / (p - 1)) := by rw [pow_add, pow_mul, pow_one]
    calc
      x ^ r = x * (x ^ (p - 1)) ^ (r / (p - 1)) := hpow
      _ ≡ x * 1 [MOD p] := by
        simpa using Nat.ModEq.mul_left x (hfermat.pow (r / (p - 1)))
      _ = x := by simp

/-- For every positive exponent congruent to 1 modulo `p - 1`, the Franel
number is congruent to the binomial row sum `2^n`. -/
theorem franel_modEq_two_pow_of_exp_modEq_one {p r n : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hrmod : r % (p - 1) = 1) :
    franel r n ≡ 2 ^ n [MOD p] := by
  have hterms : ∀ k ∈ range (n + 1), n.choose k ^ r ≡ n.choose k [MOD p] := by
    intro k hk
    exact pow_modEq_self_of_exp_modEq_one (x := n.choose k) hp hr hrmod
  have hsum := Nat.ModEq.sum hterms
  simpa [franel, Nat.sum_range_choose] using hsum

/-- For primes greater than two, exponents congruent to 1 modulo `p - 1`
cannot have `p` divide any Franel term. -/
theorem no_prime_divisor_franel_of_exp_modEq_one {p r n : ℕ} (hp : p.Prime)
    (hp3 : 2 < p) (hr : 0 < r) (hrmod : r % (p - 1) = 1) :
    ¬ p ∣ franel r n := by
  intro hdiv
  have hsum := franel_modEq_two_pow_of_exp_modEq_one (n := n) hp hr hrmod
  have hzero : franel r n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv
  have hpowzero := hsum.symm.trans hzero
  have hpowdvd : p ∣ 2 ^ n := Nat.modEq_zero_iff_dvd.mp hpowzero
  have hpdvd : p ∣ 2 := hp.dvd_of_dvd_pow hpowdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdvd
  omega

end OeisA242174
