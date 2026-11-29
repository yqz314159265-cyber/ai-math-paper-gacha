import Gacha.GaussianFib

namespace MathGacha

/-- Every Gaussian unit has order dividing four. The coordinate proof uses
only the unit norm equation. -/
theorem gaussianCube_unit_fourth_power (u : GaussianIntˣ) :
    (u : GaussianInt) ^ 4 = 1 := by
  have hu := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).2 u.isUnit
  generalize hw : (u : GaussianInt) = w at hu ⊢
  rcases w with ⟨a,b⟩
  change a*a - (-1)*b*b = 1 at hu
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a+1), sq_nonneg (a-1)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b+1), sq_nonneg (b-1)]
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at hu <;> decide +kernel

/-- For a cube, the Gaussian unit in an association may be absorbed into the
root. Taking a sixth power as a cube leaves a square Gaussian norm. -/
theorem gaussianCube_absorb_unit {v s w : GaussianInt}
    (h : Associated v (s * w^6)) :
    ∃ t : GaussianInt, v = s * t^3 ∧ t.norm = w.norm^2 := by
  obtain ⟨u, hu⟩ := h.symm
  have hfour := gaussianCube_unit_fourth_power u
  have hnine : (u : GaussianInt)^9 = (u : GaussianInt) := by
    calc
      _ = ((u : GaussianInt)^4)^2 * (u : GaussianInt) := by ring
      _ = _ := by rw [hfour]; ring
  have hunitNorm := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).2 u.isUnit
  refine ⟨w ^ 2 * (u : GaussianInt)^3, ?_, ?_⟩
  · calc
      v = (s * w^6) * (u : GaussianInt) := hu.symm
      _ = (s * w^6) * (u : GaussianInt)^9 := by rw [hnine]
      _ = _ := by ring
  · simp only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul, hunitNorm, mul_one]

/-- The imaginary coefficient of a Gaussian cube gives a binary cubic form. -/
theorem gaussianCube_im_thue (a b e : ℤ) :
    (((⟨2,e⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt)^3).im) =
      e * (a^3-3*a*b^2) + 2*(3*a^2*b-b^3) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul]
  ring

end MathGacha
