import Mathlib.Tactic

namespace MathGacha

def thueCubic (t b : ℤ) : ℤ := t^3 - 15*b^2*t + 20*b^3

def thueFirst (t b : ℤ) : Prop := -5*b ≤ t ∧ t ≤ -4*b
def thueSecond (t b : ℤ) : Prop := b ≤ t ∧ t ≤ 2*b
def thueThird (t b : ℤ) : Prop := 5*b ≤ 2*t ∧ t ≤ 3*b

theorem thueCubic_abs_two_intervals {t b : ℤ} (hb : 2 ≤ b)
    (habs : |thueCubic t b| = 2) :
    thueFirst t b ∨ thueSecond t b ∨ thueThird t b := by
  have hb0 : 0 < b := by omega
  have habsle : |thueCubic t b| ≤ 2 := by rw [habs]
  by_cases hleft : t < -5*b
  · let u := -5*b-t
    have hu : 0 < u := by dsimp [u]; omega
    have he : thueCubic t b = -30*b^3-60*b^2*u-15*b*u^2-u^3 := by
      dsimp [thueCubic, u]
      ring
    have hf : thueCubic t b ≤ -3 := by
      rw [he]
      have hbpos : 0 ≤ b := by omega
      nlinarith [mul_nonneg (sq_nonneg b) hu.le,
        mul_nonneg hbpos (sq_nonneg u), mul_nonneg (sq_nonneg b) (sq_nonneg u)]
    have hlow := (abs_le.mp habsle).1
    linarith
  · have hleft' : -5*b ≤ t := by omega
    by_cases hfirst : t ≤ -4*b
    · exact Or.inl ⟨hleft', hfirst⟩
    · have hfirst' : -4*b < t := by omega
      by_cases hmid : t ≤ b
      · let u := b-t
        have hu : 0 ≤ u := by dsimp [u]; omega
        have hu5 : u ≤ 5*b := by dsimp [u]; omega
        have hquad : 12*b^2+3*b*u-u^2 ≥ 2*b^2 := by
          have hprod : 0 ≤ (5*b-u)*(2*b+u) :=
            mul_nonneg (by omega) (by positivity)
          nlinarith
        have he : thueCubic t b = 6*b^3+u*(12*b^2+3*b*u-u^2) := by
          dsimp [thueCubic, u]
          ring
        have hf : 3 ≤ thueCubic t b := by
          rw [he]
          have hbpos : 0 ≤ b := by omega
          have hprod := mul_nonneg hu (show 0 ≤ 12*b^2+3*b*u-u^2 by nlinarith [hquad])
          nlinarith
        have hupp := (abs_le.mp habsle).2
        linarith
      · have hmid' : b < t := by omega
        by_cases hsecond : t ≤ 2*b
        · exact Or.inr (Or.inl ⟨by omega, hsecond⟩)
        · have hsecond' : 2*b < t := by omega
          by_cases hgap : 2*t < 5*b
          · let u := t-2*b
            have hu : 0 < u := by dsimp [u]; omega
            have hu2 : 2*u ≤ b := by dsimp [u]; omega
            have hu2a : 2*u^2 ≤ b*u := by
              have hprod : 0 ≤ u*(b-2*u) := mul_nonneg hu.le (by omega)
              nlinarith
            have hu2b : 2*b*u ≤ b^2 := by
              have hprod : 0 ≤ b*(b-2*u) := mul_nonneg (by omega) (by omega)
              nlinarith
            have huSq : 4*u^2 ≤ b^2 := by nlinarith
            have hbu : 24*b*u^2 ≤ 6*b^3 := by
              have hmul := mul_le_mul_of_nonneg_left huSq (show 0 ≤ 6*b by positivity)
              nlinarith
            have huCube : 8*u^3 ≤ b^3 := by
              have hmul₁ := mul_le_mul_of_nonneg_right hu2 (show 0 ≤ 4*u^2 by positivity)
              have hmul₂ := mul_le_mul_of_nonneg_left huSq (show 0 ≤ b by omega)
              nlinarith
            have huCubeNonneg : 0 ≤ u^3 := by positivity
            have hbCube : 8 ≤ b^3 := by
              have hbSq : 4 ≤ b^2 := by
                nlinarith [mul_self_le_mul_self (by omega : 0 ≤ (2:ℤ)) hb]
              calc
                8 ≤ 4*b := by nlinarith
                _ ≤ b^3 := by
                  nlinarith [mul_le_mul_of_nonneg_right hbSq (by omega : 0 ≤ b)]
            have he : thueCubic t b = -2*b^3-3*b^2*u+6*b*u^2+u^3 := by
              dsimp [thueCubic, u]
              ring
            have hf : thueCubic t b ≤ -3 := by
              rw [he]
              have hbpos : 0 ≤ b := by omega
              nlinarith [hbu, huCube, huCubeNonneg, hbCube]
            have hupp := (abs_le.mp habsle).1
            linarith
          · have hgap' : 5*b ≤ 2*t := by omega
            by_cases hthird : t ≤ 3*b
            · exact Or.inr (Or.inr ⟨hgap', hthird⟩)
            · let u := t-3*b
              have hu : 0 < u := by dsimp [u]; omega
              have he : thueCubic t b = 2*b^3+12*b^2*u+9*b*u^2+u^3 := by
                dsimp [thueCubic, u]
                ring
              have hf : 3 ≤ thueCubic t b := by
                rw [he]
                have hbpos : 0 ≤ b := by omega
                nlinarith [mul_nonneg (sq_nonneg b) hu.le,
                  mul_nonneg hbpos (sq_nonneg u), mul_nonneg (sq_nonneg b) (sq_nonneg u)]
              have hupp := (abs_le.mp habsle).2
              linarith

def thueQuadraticGap (t b p q : ℤ) : ℤ :=
  (q*t)^2 + (q*t)*(b*p) + (b*p)^2 - 15*(b*q)^2

theorem thueQuadraticGap_first {t b p q : ℤ} (hb : 0 < b) (hq : 0 < q)
    (ht : thueFirst t b) (hp : thueFirst p q) :
    3*(b*q)^2 ≤ |thueQuadraticGap t b p q| := by
  let x := q*t
  let y := b*p
  let z := b*q
  have hz : 0 < z := mul_pos hb hq
  have hx : x ≤ -4*z := by dsimp [x,z]; nlinarith [mul_le_mul_of_nonneg_right ht.2 hq.le]
  have hy : y ≤ -4*z := by dsimp [y,z]; nlinarith [mul_le_mul_of_nonneg_right hp.2 hq.le]
  have hxz : x*z ≤ -4*z^2 := by nlinarith [mul_le_mul_of_nonneg_right hx hz.le]
  have hyz : y*z ≤ -4*z^2 := by nlinarith [mul_le_mul_of_nonneg_right hy hz.le]
  have hnx : 4*z ≤ -x := by linarith
  have hny : 4*z ≤ -y := by linarith
  have hxsq : 16*z^2 ≤ x^2 := by
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 4*z) hnx
    nlinarith only [hs]
  have hysq : 16*z^2 ≤ y^2 := by
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 4*z) hny
    nlinarith only [hs]
  have hxy : 16*z^2 ≤ x*y := by
    have hm := mul_le_mul hnx hny (by positivity : 0 ≤ 4*z) (by linarith : 0 ≤ -x)
    nlinarith only [hm]
  have hgap : 3*z^2 ≤ thueQuadraticGap t b p q := by
    dsimp [thueQuadraticGap, x, y, z]
    nlinarith [hxsq, hysq, hxy]
  have hnonneg : 0 ≤ thueQuadraticGap t b p q := by nlinarith
  rw [abs_of_nonneg hnonneg]
  simpa [z] using hgap

theorem thueQuadraticGap_second {t b p q : ℤ} (hb : 0 < b) (hq : 0 < q)
    (ht : thueSecond t b) (hp : thueSecond p q) :
    3*(b*q)^2 ≤ |thueQuadraticGap t b p q| := by
  let x := q*t
  let y := b*p
  let z := b*q
  have hz : 0 < z := mul_pos hb hq
  have hxlo : z ≤ x := by dsimp [x,z]; nlinarith [mul_le_mul_of_nonneg_right ht.1 hq.le]
  have hxhi : x ≤ 2*z := by dsimp [x,z]; nlinarith [mul_le_mul_of_nonneg_right ht.2 hq.le]
  have hylo : z ≤ y := by dsimp [y,z]; nlinarith [mul_le_mul_of_nonneg_left hp.1 hb.le]
  have hyhi : y ≤ 2*z := by dsimp [y,z]; nlinarith [mul_le_mul_of_nonneg_left hp.2 hb.le]
  have hxsq : x^2 ≤ 4*z^2 := by
    have hs := mul_self_le_mul_self (by nlinarith : 0 ≤ x) hxhi
    nlinarith only [hs]
  have hysq : y^2 ≤ 4*z^2 := by
    have hs := mul_self_le_mul_self (by nlinarith : 0 ≤ y) hyhi
    nlinarith only [hs]
  have hxy : x*y ≤ 4*z^2 := by
    have hm := mul_le_mul hxhi hyhi (by linarith : 0 ≤ y) (by linarith : 0 ≤ 2*z)
    linarith only [hm]
  have hgap : thueQuadraticGap t b p q ≤ -3*z^2 := by
    dsimp [thueQuadraticGap, x, y, z]
    nlinarith [hxsq, hysq, hxy]
  have hnonpos : thueQuadraticGap t b p q ≤ 0 := by nlinarith
  rw [abs_of_nonpos hnonpos]
  nlinarith [hgap]

theorem thueQuadraticGap_third {t b p q : ℤ} (hb : 0 < b) (hq : 0 < q)
    (ht : thueThird t b) (hp : thueThird p q) :
    3*(b*q)^2 ≤ |thueQuadraticGap t b p q| := by
  let x := q*t
  let y := b*p
  let z := b*q
  have hz : 0 < z := mul_pos hb hq
  have hxlo : 5*z ≤ 2*x := by dsimp [x,z]; nlinarith [mul_le_mul_of_nonneg_right ht.1 hq.le]
  have hylo : 5*z ≤ 2*y := by dsimp [y,z]; nlinarith [mul_le_mul_of_nonneg_left hp.1 hb.le]
  have hxpos : 0 ≤ x := by nlinarith
  have hypos : 0 ≤ y := by nlinarith
  have hxsq : 6*z^2 ≤ x^2 := by
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 5*z) hxlo
    nlinarith only [hs]
  have hysq : 6*z^2 ≤ y^2 := by
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 5*z) hylo
    nlinarith only [hs]
  have hxy : 6*z^2 ≤ x*y := by
    have hm := mul_le_mul hxlo hylo (by positivity : 0 ≤ 5*z)
      (by nlinarith : 0 ≤ 2*x)
    nlinarith only [hm]
  have hgap : 3*z^2 ≤ thueQuadraticGap t b p q := by
    dsimp [thueQuadraticGap, x, y, z]
    nlinarith [hxsq, hysq, hxy]
  have hnonneg : 0 ≤ thueQuadraticGap t b p q := by nlinarith
  rw [abs_of_nonneg hnonneg]
  simpa [z] using hgap

end MathGacha
