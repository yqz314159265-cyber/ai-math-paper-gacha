import AperyCoeff
import A005258PrimeMinusOne
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

namespace AperyScaledCoefficients

/-- Natural-number coefficient in the Apéry polynomial. -/
def aperyCoeffNat (n k : ℕ) : ℕ := n.choose k ^ 2 * (n + k).choose k

/-- Scaling a row by a prime preserves divisibility of every positive interior coefficient. -/
theorem row_scale_prime_dvd {p n k : ℕ} (hp : Nat.Prime p)
    (hrow : ∀ j, 0 < j → j < n → p ∣ aperyCoeffNat n j)
    (hk0 : 0 < k) (hkn : k < p * n) :
    p ∣ aperyCoeffNat (p * n) k := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  by_cases hpk : p ∣ k
  · rcases hpk with ⟨j, rfl⟩
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun hj => by
      subst j
      simp at hk0)
    have hjn : j < n := by
      have hmul : p * j < p * n := by simpa [Nat.mul_assoc, Nat.mul_comm] using hkn
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le p)
    have hchoose₁ :
        (p * n).choose (p * j) ≡ n.choose j [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := p * n) (k := p * j) (p := p)
      simpa [Nat.mul_mod_right, Nat.mul_div_left, hp.pos] using h
    have hchoose₂ :
        (p * n + p * j).choose (p * j) ≡ (n + j).choose j [MOD p] := by
      have hnum : p * n + p * j = p * (n + j) := by ring
      rw [hnum]
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := p * (n + j)) (k := p * j) (p := p)
      simpa [Nat.mul_mod_right, Nat.mul_div_left, hp.pos] using h
    have hcoeff :
        aperyCoeffNat (p * n) (p * j) ≡ aperyCoeffNat n j [MOD p] := by
      dsimp [aperyCoeffNat]
      exact (hchoose₁.pow 2).mul hchoose₂
    exact Nat.modEq_zero_iff_dvd.mp <|
      hcoeff.trans (Nat.modEq_zero_iff_dvd.mpr (hrow j hj0 hjn))
  · have hkmod : k % p ≠ 0 := by
      intro hz
      apply hpk
      exact Nat.dvd_of_mod_eq_zero hz
    have hchoose :
        (p * n).choose k ≡ 0 [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := p * n) (k := k) (p := p)
      have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
      simpa [Nat.mul_mod_right, Nat.mul_div_left, hp.pos,
        Nat.choose_eq_zero_of_lt hkmodpos] using h
    have hdiv : p ∣ (p * n).choose k :=
      Nat.modEq_zero_iff_dvd.mp hchoose
    have hsq : p ∣ (p * n).choose k ^ 2 :=
      dvd_trans hdiv (dvd_pow_self _ (by decide : 2 ≠ 0))
    exact dvd_mul_of_dvd_left hsq _

/-- Interior natural Apéry coefficients at `n=(p-1)p^r` are divisible by p. -/
theorem scaled_interior_dvd_nat {p r k : ℕ} (hp : Nat.Prime p)
    (hk0 : 0 < k) (hkn : k < (p - 1) * p ^ r) :
    p ∣ aperyCoeffNat ((p - 1) * p ^ r) k := by
  induction r generalizing k with
  | zero =>
      simp only [pow_zero, Nat.mul_one] at hkn
      have hklt : k < p := by omega
      have hbase : p ∣ (p - 1).choose k ^ 2 * (p - 1 + k).choose k := by
        have hsecond : p ∣ (p - 1 + k).choose k :=
          OeisA5258PrimeMinusOne.prime_dvd_choose_p_sub_one_add hp hk0 hklt
        exact dvd_mul_of_dvd_right hsecond _
      simpa [aperyCoeffNat, pow_zero, Nat.mul_one] using hbase
  | succ r ih =>
      have hrow : ∀ j, 0 < j → j < (p - 1) * p ^ r →
          p ∣ aperyCoeffNat ((p - 1) * p ^ r) j := by
        intro j hj0 hjn
        exact ih hj0 hjn
      have hbound : k < p * ((p - 1) * p ^ r) := by
        calc
          k < (p - 1) * p ^ (r + 1) := hkn
          _ = p * ((p - 1) * p ^ r) := by rw [pow_succ]; ring
      have hscaled := row_scale_prime_dvd hp hrow hk0 hbound
      simpa [aperyCoeffNat, pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using hscaled

/-- Integer coefficient divisibility for the infinite scaled family. -/
theorem aperyInt_scaled_interior_coeff_dvd {p r k : ℕ} (hp : Nat.Prime p)
    (hk0 : 0 < k) (hkn : k < (p - 1) * p ^ r) :
    (p : ℤ) ∣
      (AperyCoeffStudy.aperyInt ((p - 1) * p ^ r)).coeff k := by
  have hnat := scaled_interior_dvd_nat hp hk0 hkn
  have hcast : (p : ℤ) ∣ (aperyCoeffNat ((p - 1) * p ^ r) k : ℤ) := by
    exact_mod_cast hnat
  rw [AperyCoeffStudy.aperyInt_coeff_of_le_as_casts
    ((p - 1) * p ^ r) k (Nat.le_of_lt hkn)]
  simpa [aperyCoeffNat, Nat.cast_mul, Nat.cast_pow] using hcast

end AperyScaledCoefficients
