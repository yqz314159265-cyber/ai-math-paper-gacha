import Gacha.OddFibCubes
import Gacha.GaussianThueReduction
import Mathlib.Tactic

namespace MathGacha

/-- Odd-index Fibonacci cubes correspond exactly to integral solutions of the
associated binary cubic Thue equation with square norm. -/
theorem fibonacciOddCubeIffThueNorm (z : ℕ) :
    (∃ k:ℕ, Nat.fib (2*k+1)=z^3) ↔
      ∃ a b:ℤ,
        a^3+6*a^2*b-3*a*b^2-2*b^3=2 ∧
        a^2+b^2=(z:ℤ)^2 := by
  constructor
  · intro hFib
    obtain ⟨Y,hYdiv,hYeq⟩ := (oddFibCubeIffMordell z).1 hFib
    rcases hYdiv with ⟨y,hy⟩
    have hyNat : y^2+4=5*z^6 := by
      rw [hy] at hYeq
      nlinarith [hYeq]
    have hyInt : (y:ℤ)^2+4=5*(z:ℤ)^6 := by exact_mod_cast hyNat
    exact (gaussianMordellIffThue (z:ℤ)).1 ⟨(y:ℤ),hyInt⟩
  · rintro ⟨a,b,hThue,hNorm⟩
    obtain ⟨y,hy⟩ := (gaussianMordellIffThue (z:ℤ)).2 ⟨a,b,hThue,hNorm⟩
    have hyAbs : ((y.natAbs:ℤ)^2)+4=5*(z:ℤ)^6 := by
      simpa [Int.natCast_natAbs] using hy
    have hyNat : y.natAbs^2+4=5*z^6 := by exact_mod_cast hyAbs
    refine (oddFibCubeIffMordell z).2 ⟨5*y.natAbs, ⟨y.natAbs,rfl⟩, ?_⟩
    nlinarith [hyNat]

end MathGacha
