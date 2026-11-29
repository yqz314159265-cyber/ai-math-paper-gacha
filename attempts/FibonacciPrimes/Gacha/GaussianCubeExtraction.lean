import Gacha.GaussianCubeCoprime
import Gacha.GaussianFib
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic

open GaussianInt
open scoped ComplexConjugate

namespace MathGacha

/-- A solution of `y^2 + 4 = 5 z^6` yields one of the two Gaussian prime
factors of 5, times a sixth power, up to association. The two orientations in
the conclusion are `Associated (y+2i) ((2±i) * w^6)`. -/
theorem gaussianCubePair_associated_sixth {y z : ℤ} (hy : Odd y)
    (he : y ^ 2 + 4 = 5 * z ^ 6) :
    ∃ w : GaussianInt,
      Associated (gaussianCubePair y) ((⟨2, 1⟩ : GaussianInt) * w ^ 6) ∨
      Associated (gaussianCubePair y) ((⟨2, -1⟩ : GaussianInt) * w ^ 6) := by
  let G : GaussianInt := gaussianCubePair y
  let π : GaussianInt := ⟨2, 1⟩
  let πbar : GaussianInt := ⟨2, -1⟩

  have hbar : star π = πbar := by
    ext <;> simp [π, πbar]
  have hfive : (5 : GaussianInt) = π * πbar := by
    ext <;> simp [π, πbar]

  have hπnorm : π.norm.natAbs = 5 := by
    norm_num [π, Zsqrtd.norm_def]
  have hπprime : Prime π :=
    (irreducible_iff_prime).mp
      (gaussianFibIrreducibleOfPrimeNorm (p := 5) (by norm_num) hπnorm)

  have hnorm : G.norm = y ^ 2 + 4 := by
    simp [G, gaussianCubePair, Zsqrtd.norm_def]
    ring
  have hpair : G * star G = (5 : GaussianInt) * (z : GaussianInt) ^ 6 := by
    calc
      G * star G = (G.norm : GaussianInt) := (Zsqrtd.norm_eq_mul_conj G).symm
      _ = ((y ^ 2 + 4 : ℤ) : GaussianInt) := by rw [hnorm]
      _ = ((5 * z ^ 6 : ℤ) : GaussianInt) :=
        congrArg (fun n : ℤ => (n : GaussianInt)) he
      _ = (5 : GaussianInt) * (z : GaussianInt) ^ 6 := by simp

  have hcopG : IsCoprime G (star G) := by
    simpa [G] using gaussianCubePair_coprime hy

  have hπdiv : π ∣ G ∨ π ∣ star G := by
    have hdiv : π ∣ G * star G := by
      refine ⟨πbar * (z : GaussianInt) ^ 6, ?_⟩
      rw [hpair, hfive]
      ring
    exact hπprime.dvd_mul.mp hdiv

  have extract {s : GaussianInt} (hss : s * star s = 5)
      (hsG : s ∣ G) : ∃ w : GaussianInt, Associated G (s * w ^ 6) := by
    obtain ⟨q, hG⟩ := hsG
    have hstarG : star G = star s * star q := by
      calc
        star G = star (s * q) := by rw [hG]
        _ = star q * star s := star_mul _ _
        _ = star s * star q := mul_comm _ _
    have hqdiv : q ∣ G := by
      refine ⟨s, ?_⟩
      rw [hG]
      ring
    have hstarqdiv : star q ∣ star G := by
      refine ⟨star s, ?_⟩
      rw [hstarG]
      ring
    have hcopq : IsCoprime q (star q) := hcopG.mono hqdiv hstarqdiv

    have hmul : (s * star s) * (q * star q) = G * star G := by
      rw [hstarG, hG]
      ring
    have hqpower : q * star q = (z : GaussianInt) ^ 6 := by
      have hmul' : (5 : GaussianInt) * (q * star q) =
          (5 : GaussianInt) * (z : GaussianInt) ^ 6 := by
        calc
          (5 : GaussianInt) * (q * star q) =
              (s * star s) * (q * star q) := by rw [hss]
          _ = G * star G := hmul
          _ = (5 : GaussianInt) * (z : GaussianInt) ^ 6 := hpair
      exact mul_left_cancel₀ (by norm_num : (5 : GaussianInt) ≠ 0) hmul'

    let _ : GCDMonoid GaussianInt := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
    have hgcd : IsUnit (gcd q (star q)) := gcd_isUnit_iff_isRelPrime.mpr hcopq.isRelPrime
    obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow hgcd hqpower
    refine ⟨w, ?_⟩
    rw [hG]
    exact hw.symm.mul_left s

  rcases hπdiv with hπG | hπstarG
  · obtain ⟨w, hw⟩ := extract hfive.symm hπG
    exact ⟨w, Or.inl (by simpa [G, π] using hw)⟩
  · rcases hπstarG with ⟨t, ht⟩
    have hπbarG : πbar ∣ G := by
      refine ⟨star t, ?_⟩
      simpa [hbar, mul_comm] using congrArg star ht
    have hπbarfive : πbar * star πbar = (5 : GaussianInt) := by
      calc
        πbar * star πbar = star π * star (star π) := by rw [← hbar]
        _ = star π * π := by rw [star_star]
        _ = π * star π := mul_comm _ _
        _ = 5 := hfive.symm
    obtain ⟨w, hw⟩ := extract hπbarfive hπbarG
    exact ⟨w, Or.inr (by simpa [G, πbar] using hw)⟩

end MathGacha
