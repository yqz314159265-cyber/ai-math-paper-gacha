import AperyCoeff
import AperyEisensteinCriterion
import AperyPowerTwoCoefficients
import A005258PrimeMinusOne
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Two infinite parameter families of irreducible Apéry polynomials.  The
coefficient arithmetic is transferred to the integer mirror criterion in
`AperyEisensteinCriterion`.
-/

namespace AperyFamilies

open OeisA5258

/-- Interior integer Apéry coefficients at `n = p - 1` are divisible by p. -/
theorem primeMinusOne_interior_coeff_dvd {p k : ℕ} (hp : Nat.Prime p)
    (hk0 : 0 < k) (hkn : k < p - 1) :
    (p : ℤ) ∣ (AperyCoeffStudy.aperyInt (p - 1)).coeff k := by
  have hklt : k < p := by omega
  have hfactor : p ∣ Nat.choose (p - 1 + k) k :=
    OeisA5258PrimeMinusOne.prime_dvd_choose_p_sub_one_add hp hk0 hklt
  have hcoeffNat :
      p ∣ Nat.choose (p - 1) k ^ 2 * Nat.choose (p - 1 + k) k :=
    dvd_mul_of_dvd_right hfactor _
  have hcoeffInt :
      (p : ℤ) ∣
        ((Nat.choose (p - 1) k ^ 2 * Nat.choose (p - 1 + k) k : ℕ) : ℤ) := by
    exact_mod_cast hcoeffNat
  rw [AperyCoeffStudy.aperyInt_coeff_of_le_as_casts (p - 1) k (by omega)]
  simpa only [Nat.cast_mul, Nat.cast_pow] using hcoeffInt

/-- The leading integer coefficient at `n=p-1` has p-valuation one. -/
theorem primeMinusOne_leading_coeff_dvd {p : ℕ} (hp : Nat.Prime p) :
    (p : ℤ) ∣ (AperyCoeffStudy.aperyInt (p - 1)).coeff (p - 1) := by
  let c : ℕ := Nat.choose (2 * p - 2) (p - 1)
  have hfac : c.factorization p = 1 := by
    simpa [c] using OeisA5258PrimeMinusOne.central_choose_factorization_eq_one hp
  have hcne : c ≠ 0 := by
    apply (Nat.choose_pos (by omega : p - 1 ≤ 2 * p - 2)).ne'
  have hle : 1 ≤ c.factorization p := by rw [hfac]
  have hdivNat : p ∣ c := by
    simpa [c] using (hp.pow_dvd_iff_le_factorization hcne).2 hle
  have hdivInt : (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hdivNat
  have htop :
      (AperyCoeffStudy.aperyInt (p - 1)).coeff (p - 1) = (c : ℤ) := by
    simpa [c, show 2 * (p - 1) = 2 * p - 2 by omega] using
      AperyCoeffStudy.aperyInt_coeff_at_n (p - 1)
  rw [htop]
  exact hdivInt

/-- The leading integer coefficient at `n=p-1` is not divisible by p squared. -/
theorem primeMinusOne_leading_coeff_not_dvd_sq {p : ℕ} (hp : Nat.Prime p) :
    ¬ (p : ℤ) ^ 2 ∣ (AperyCoeffStudy.aperyInt (p - 1)).coeff (p - 1) := by
  let c : ℕ := Nat.choose (2 * p - 2) (p - 1)
  have hfac : c.factorization p = 1 := by
    simpa [c] using OeisA5258PrimeMinusOne.central_choose_factorization_eq_one hp
  have hcne : c ≠ 0 := by
    apply (Nat.choose_pos (by omega : p - 1 ≤ 2 * p - 2)).ne'
  have hnotNat : ¬ p ^ 2 ∣ c := by
    intro hdvd
    have hle := (hp.pow_dvd_iff_le_factorization hcne).1 hdvd
    rw [hfac] at hle
    omega
  have htop :
      (AperyCoeffStudy.aperyInt (p - 1)).coeff (p - 1) = (c : ℤ) := by
    simpa [c, show 2 * (p - 1) = 2 * p - 2 by omega] using
      AperyCoeffStudy.aperyInt_coeff_at_n (p - 1)
  rw [htop]
  intro hdvd
  apply hnotNat
  exact_mod_cast hdvd

/-- For every prime `p`, the Apéry polynomial at `n=p-1` is irreducible. -/
theorem aperyPoly_irreducible_primeMinusOne (p : ℕ) (hp : Nat.Prime p) :
    Irreducible (OeisA5258.aperyPoly (p - 1)) := by
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact AperyCoeffStudy.aperyPoly_irreducible_of_prime_eisenstein p (p - 1) hp hn
    (fun k hk0 hkn => primeMinusOne_interior_coeff_dvd hp hk0 hkn)
    (primeMinusOne_leading_coeff_dvd hp)
    (primeMinusOne_leading_coeff_not_dvd_sq hp)

/-- Every interior integer Apéry coefficient at `n=2^r` is divisible by 2. -/
theorem twoPow_interior_coeff_dvd (r k : ℕ) (hk0 : 0 < k)
    (hkn : k < 2 ^ r) :
    (2 : ℤ) ∣ (AperyCoeffStudy.aperyInt (2 ^ r)).coeff k := by
  have hdivNat : 2 ∣ OeisA5258PowerTwo.aperyCoeff (2 ^ r) k :=
    OeisA5258PowerTwo.aperyCoeff_even_of_pos hk0
  have hdivCast :
      (2 : ℤ) ∣ (OeisA5258PowerTwo.aperyCoeff (2 ^ r) k : ℤ) := by
    exact_mod_cast hdivNat
  rw [AperyCoeffStudy.aperyInt_coeff_of_le_as_casts (2 ^ r) k (Nat.le_of_lt hkn)]
  simpa [OeisA5258PowerTwo.aperyCoeff, Nat.cast_mul, Nat.cast_pow] using hdivCast

/-- The leading integer coefficient at `n=2^r` has 2-valuation one. -/
theorem twoPow_leading_coeff_dvd (r : ℕ) :
    (2 : ℤ) ∣ (AperyCoeffStudy.aperyInt (2 ^ r)).coeff (2 ^ r) := by
  have hfac : (Nat.choose (2 * 2 ^ r) (2 ^ r)).factorization 2 = 1 := by
    have h := OeisA5258PowerTwo.aperyCoeff_top_two_pow_factorization r
    rw [OeisA5258PowerTwo.aperyCoeff_top] at h
    exact h
  have hcne : Nat.choose (2 * 2 ^ r) (2 ^ r) ≠ 0 :=
    (Nat.choose_pos (by omega : 2 ^ r ≤ 2 * 2 ^ r)).ne'
  have hle : 1 ≤ (Nat.choose (2 * 2 ^ r) (2 ^ r)).factorization 2 := by
    rw [hfac]
  have hdivNat : 2 ∣ Nat.choose (2 * 2 ^ r) (2 ^ r) := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hcne).2 hle
  have hdivInt : (2 : ℤ) ∣ (Nat.choose (2 * 2 ^ r) (2 ^ r) : ℤ) := by
    exact_mod_cast hdivNat
  rw [AperyCoeffStudy.aperyInt_coeff_at_n (2 ^ r)]
  exact hdivInt

/-- The leading integer coefficient at `n=2^r` is not divisible by 4. -/
theorem twoPow_leading_coeff_not_dvd_sq (r : ℕ) :
    ¬ (2 : ℤ) ^ 2 ∣ (AperyCoeffStudy.aperyInt (2 ^ r)).coeff (2 ^ r) := by
  have hfac : (Nat.choose (2 * 2 ^ r) (2 ^ r)).factorization 2 = 1 := by
    have h := OeisA5258PowerTwo.aperyCoeff_top_two_pow_factorization r
    rw [OeisA5258PowerTwo.aperyCoeff_top] at h
    exact h
  have hcne : Nat.choose (2 * 2 ^ r) (2 ^ r) ≠ 0 :=
    (Nat.choose_pos (by omega : 2 ^ r ≤ 2 * 2 ^ r)).ne'
  have hnotNat : ¬ 2 ^ 2 ∣ Nat.choose (2 * 2 ^ r) (2 ^ r) := by
    intro hdvd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hcne).1 hdvd
    rw [hfac] at hle
    omega
  rw [AperyCoeffStudy.aperyInt_coeff_at_n (2 ^ r)]
  intro hdvd
  apply hnotNat
  exact_mod_cast hdvd

/-- For every natural `r`, the Apéry polynomial at `n=2^r` is irreducible. -/
theorem aperyPoly_irreducible_twoPow (r : ℕ) :
    Irreducible (OeisA5258.aperyPoly (2 ^ r)) := by
  exact AperyCoeffStudy.aperyPoly_irreducible_of_prime_eisenstein 2 (2 ^ r)
    Nat.prime_two (by positivity)
    (fun k hk0 hkn => twoPow_interior_coeff_dvd r k hk0 hkn)
    (twoPow_leading_coeff_dvd r)
    (twoPow_leading_coeff_not_dvd_sq r)

end AperyFamilies
