import Gacha.PellFib

namespace MathGacha

/-- The restricted Mordell equation for a cube at an odd Fibonacci index.
The converse uses the complete Pell parametrization already proved locally. -/
theorem oddFibCubeIffMordell (z : ℕ) :
    (∃ k : ℕ, Nat.fib (2*k+1) = z^3) ↔
      ∃ Y : ℕ, 5 ∣ Y ∧ Y^2 + 100 = (5*z^2)^3 := by
  constructor
  · rintro ⟨k,h⟩
    have he := pellConicOddFibPell k
    change (pellConicOddLucas k)^2 + 4 = 5*(Nat.fib (2*k+1))^2 at he
    rw [h] at he
    refine ⟨5*pellConicOddLucas k, dvd_mul_right _ _, ?_⟩
    nlinarith only [he]
  · rintro ⟨Y,⟨y,rfl⟩,h⟩
    have he : pellConicPoint y (z^3) := by
      unfold pellConicPoint
      nlinarith only [h]
    obtain ⟨k,_,hy⟩ := pellConicPointsAreOddFibonacci he
    exact ⟨k,hy.symm⟩

/-- For the restricted curve, even the complete ambient list contains only
one admissible abscissa of the form 5 z². -/
theorem cubeBaseOfMordellList {z Y : ℕ}
    (h : (5*z^2=5 ∧ Y=5) ∨ (5*z^2=10 ∧ Y=30) ∨ (5*z^2=34 ∧ Y=198)) :
    z = 1 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  all_goals
    have hz : z ≤ 2 := by
      by_contra! hh
      have h3 : 3 ≤ z := by omega
      nlinarith only [h,Nat.mul_self_le_mul_self h3]
    interval_cases z <;> norm_num at *

end MathGacha
