import Gacha.ThueGapData
import Gacha.ThueSmall

namespace MathGacha

/-- The small integer search and the rational-approximation certificates join
at denominator one hundred. -/
theorem thueNoRootPosDenominator {t b : ℤ} (hb : 2 ≤ b) (hmax : b ≤ 10^1000) :
    |thueCubic t b| ≠ 2 := by
  by_cases hsmall : b ≤ 100
  · exact thueSmallNoRoot hb hsmall
  · exact thueGapBands_exclude thueTableCoverage thueTableChecks (by omega) hmax

/-- With the square-norm condition, one solution remains throughout the
certified denominator range. -/
theorem thueBoundedSquareNorm {a b : ℤ} {z : ℕ}
    (h : a^3+6*a^2*b-3*a*b^2-2*b^3=2) (hs : a^2+b^2=(z:ℤ)^2)
    (hb : |b| ≤ 10^1000) : z = 1 := by
  by_cases hsmall : |b| ≤ 1
  · exact thueSmallSquareNorm h hs hsmall
  let t := a+2*b
  have he : thueCubic t b = 2 := by dsimp [t, thueCubic]; linarith only [h]
  by_cases hpos : 0 ≤ b
  · rw [abs_of_nonneg hpos] at hb hsmall
    exact (thueNoRootPosDenominator (t := t) (by omega) hb (by rw [he]; decide)).elim
  · have hneg : b < 0 := by omega
    rw [abs_of_neg hneg] at hb hsmall
    have hnegroot : thueCubic (-t) (-b) = -2 := by
      unfold thueCubic at he ⊢
      linarith only [he]
    exact (thueNoRootPosDenominator (t := -t) (by omega) hb (by rw [hnegroot]; decide)).elim

end MathGacha
