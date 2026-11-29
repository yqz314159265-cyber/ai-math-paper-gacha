import Gacha.GaussianFib
import Mathlib.Tactic

open GaussianInt

namespace MathGacha

def gaussianCubePair (y : ℤ) : GaussianInt := ⟨y, 2⟩

/-- For odd y, the two Gaussian factors y+2i and y-2i are coprime. -/
theorem gaussianCubePair_coprime {y : ℤ} (hy : Odd y) :
    IsCoprime (gaussianCubePair y) (star (gaussianCubePair y)) := by
  rcases hy with ⟨k, hk⟩
  let z : GaussianInt := gaussianCubePair y
  let i : GaussianInt := ⟨0, 1⟩
  let t : GaussianInt := ((k ^ 2 + k + 1 : ℤ) : GaussianInt)
  change IsCoprime z (star z)
  have hdiff : z - star z = (⟨0, 4⟩ : GaussianInt) := by
    ext <;> simp [z, gaussianCubePair]
  have hi : i * (z - star z) = -(4 : GaussianInt) := by
    rw [hdiff]
    ext <;> simp [i, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hnorm : z * star z = ((y ^ 2 + 4 : ℤ) : GaussianInt) := by
    rw [show z = (⟨y, 2⟩ : GaussianInt) by rfl, Zsqrtd.mul_star]
    push_cast
    ring
  have hyid : y ^ 2 + 4 = 4 * (k ^ 2 + k + 1) + 1 := by
    rw [hk]
    ring
  refine ⟨star z + t * i, -t * i, ?_⟩
  calc
    (star z + t * i) * z + (-t * i) * star z =
        z * star z + t * (i * (z - star z)) := by ring
    _ = z * star z - t * 4 := by rw [hi]; ring
    _ = ((y ^ 2 + 4 : ℤ) : GaussianInt) - t * 4 := by rw [hnorm]
    _ = 1 := by
      rw [hyid]
      dsimp [t]
      push_cast
      ring

end MathGacha
