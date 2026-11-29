import Gacha.ThueGapBound
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace MathGacha

/-- A cubic Thue solution of absolute value two cannot coexist with a reduced
rational approximant satisfying the indicated gap and size bounds. -/
theorem thueGap_singleApproximant_excluded
    {L U b t p q : ℤ}
    (hL : 0 < L) (hLb : L ≤ b) (hbU : b ≤ U) (hUq : U < q)
    (hbpos : 0 < b) (hqpos : 0 < q)
    (hsize : 2 * q ≤ L ^ 2)
    (htb : |thueCubic t b| = 2)
    (hsmall : U * |thueCubic p q| ≤ q ^ 2)
    (hcop : Int.gcd p q = 1)
    (hquad : 3 * (b * q) ^ 2 ≤
      |(q * t) ^ 2 + (q * t) * (b * p) + (b * p) ^ 2 - 15 * (b * q) ^ 2|) :
    False := by
  let Q : ℤ := (q * t) ^ 2 + (q * t) * (b * p) + (b * p) ^ 2 - 15 * (b * q) ^ 2
  let det : ℤ := q * t - p * b
  have hident : q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q = det * Q := by
    dsimp [det, Q]
    unfold thueCubic
    ring
  have hLsq : L ^ 2 ≤ b ^ 2 := by
    have hprod : 0 ≤ (b - L) * (b + L) :=
      mul_nonneg (sub_nonneg.mpr hLb) (add_nonneg hbpos.le hL.le)
    nlinarith
  have hsizeB : 2 * q ≤ b ^ 2 := hsize.trans hLsq
  have hsizeCube : 2 * q ^ 3 ≤ b ^ 2 * q ^ 2 := by
    calc
      2 * q ^ 3 = (2 * q) * q ^ 2 := by ring
      _ ≤ b ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hsizeB (sq_nonneg q)
  have hsmallB : b * |thueCubic p q| ≤ q ^ 2 := by
    calc
      b * |thueCubic p q| ≤ U * |thueCubic p q| :=
        mul_le_mul_of_nonneg_right hbU (abs_nonneg _)
      _ ≤ q ^ 2 := hsmall
  have hsmallCube : b ^ 3 * |thueCubic p q| ≤ b ^ 2 * q ^ 2 := by
    calc
      b ^ 3 * |thueCubic p q| = b ^ 2 * (b * |thueCubic p q|) := by ring
      _ ≤ b ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_left hsmallB (sq_nonneg b)
  have htriangle :
      |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| ≤
        q ^ 3 * |thueCubic t b| + b ^ 3 * |thueCubic p q| := by
    calc
      _ = |q ^ 3 * thueCubic t b + -(b ^ 3 * thueCubic p q)| := by rw [sub_eq_add_neg]
      _ ≤ |q ^ 3 * thueCubic t b| + |-(b ^ 3 * thueCubic p q)| := abs_add_le _ _
      _ = q ^ 3 * |thueCubic t b| + b ^ 3 * |thueCubic p q| := by
        simp only [abs_mul, abs_neg, abs_of_pos (pow_pos hqpos 3),
          abs_of_pos (pow_pos hbpos 3)]
  have hnum :
      |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| ≤
        2 * q ^ 3 + b ^ 2 * q ^ 2 := by
    calc
      _ ≤ q ^ 3 * 2 + b ^ 3 * |thueCubic p q| := by simpa [htb] using htriangle
      _ ≤ 2 * q ^ 3 + b ^ 2 * q ^ 2 := by nlinarith [hsmallCube]
  have hnumSmall :
      |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| ≤ 2 * b ^ 2 * q ^ 2 := by
    nlinarith [hnum, hsizeCube]
  have hQlower : 3 * (b * q) ^ 2 ≤ |Q| := by
    simpa [Q] using hquad
  have hbqpos : 0 < b * q := mul_pos hbpos hqpos
  have hstrict :
      |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| < |Q| := by
    have hsqpos : 0 < (b * q) ^ 2 := sq_pos_of_pos hbqpos
    have hcoeff : 2 * b ^ 2 * q ^ 2 < 3 * (b * q) ^ 2 := by nlinarith
    exact lt_of_le_of_lt hnumSmall (lt_of_lt_of_le hcoeff hQlower)
  have hdetQ : |det| * |Q| =
      |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| := by
    calc
      |det| * |Q| = |det * Q| := (abs_mul _ _).symm
      _ = |q ^ 3 * thueCubic t b - b ^ 3 * thueCubic p q| := by rw [← hident]
  have hQpos : 0 < |Q| := by
    have hsqpos : 0 < (b * q) ^ 2 := sq_pos_of_pos hbqpos
    have : 0 < 3 * (b * q) ^ 2 := by positivity
    exact lt_of_lt_of_le this (by simpa [Q] using hquad)
  have hdetzero : det = 0 := by
    by_contra hne
    have hdetpos : 0 < |det| := abs_pos.mpr hne
    have hdetge : 1 ≤ |det| := by omega
    have hle : |Q| ≤ |det| * |Q| := by
      simpa using mul_le_mul_of_nonneg_right hdetge (le_of_lt hQpos)
    nlinarith [hdetQ, hstrict]
  have hqdiv : q ∣ p * b := by
    refine ⟨t, ?_⟩
    dsimp [det] at hdetzero
    nlinarith
  have hcopqp : IsCoprime q p :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)
  have hbdiv : q ∣ b := hcopqp.dvd_of_dvd_mul_left hqdiv
  have hqle : q ≤ b := Int.le_of_dvd hbpos hbdiv
  omega

end MathGacha
