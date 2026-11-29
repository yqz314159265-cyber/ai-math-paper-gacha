import Gacha.GaussianCubeExtraction
import Gacha.GaussianCubeCoordinates

namespace MathGacha

/-- Reduction modulo sixteen rules out even ordinates. -/
theorem gaussianMordell_odd_ordinate {y z : ℤ} (he : y^2 + 4 = 5*z^6) :
    Odd y := by
  rcases y.even_or_odd with ⟨k,rfl⟩ | ho
  · exfalso
    rcases z.even_or_odd with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · rcases k.even_or_odd with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> ring_nf at he <;> omega
    · ring_nf at he
      omega
  · exact ho

/-- Conjugating the root and changing its real sign converts both possible
norm-five factors into the same binary cubic equation. -/
theorem gaussianCube_signed_factor_thue {y z e : ℤ} (he : y^2 + 4 = 5*z^6)
    (hs : e = 1 ∨ e = -1) {w : GaussianInt}
    (hf : Associated (gaussianCubePair y) ((⟨2,e⟩ : GaussianInt) * w^6)) :
    ∃ a b : ℤ, a^3+6*a^2*b-3*a*b^2-2*b^3=2 ∧ a^2+b^2=z^2 := by
  obtain ⟨⟨a,b⟩, ht, _⟩ := gaussianCube_absorb_unit hf
  have him := congrArg (fun x : GaussianInt => x.im) ht
  change 2 = (((⟨2,e⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt)^3).im) at him
  rw [gaussianCube_im_thue] at him
  have hpair : (gaussianCubePair y).norm = y^2+4 := by
    change y*y-(-1)*2*2 = _
    ring
  have hnormS : (⟨2,e⟩ : GaussianInt).norm = 5 := by
    rcases hs with rfl | rfl <;> decide +kernel
  have hroot : (⟨a,b⟩ : GaussianInt).norm = a^2+b^2 := by
    change a*a-(-1)*b*b = _
    ring
  have hpow (x : GaussianInt) : (x^3).norm = x.norm^3 := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul]
  have hn := congrArg (fun x : GaussianInt => x.norm) ht
  change (gaussianCubePair y).norm =
    ((⟨2,e⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt)^3).norm at hn
  rw [hpair, Zsqrtd.norm_mul, hnormS, hpow, hroot] at hn
  have hcube : (a^2+b^2)^3 = (z^2)^3 := by linarith only [he, hn]
  have heq : a^2+b^2 = z^2 :=
    (show Odd (3:ℕ) by decide).pow_injective (R := ℤ) hcube
  rcases hs with rfl | rfl
  · exact ⟨a,b,by linarith only [him],heq⟩
  · exact ⟨-a,b,by linarith only [him],by simpa only [neg_sq] using heq⟩

/-- An exact integral criterion for the restricted Mordell equation. The norm
condition distinguishes binary cubic solutions which give a Fibonacci cube. -/
theorem gaussianMordellIffThue (z : ℤ) :
    (∃ y : ℤ, y^2+4=5*z^6) ↔
      ∃ a b : ℤ, a^3+6*a^2*b-3*a*b^2-2*b^3=2 ∧ a^2+b^2=z^2 := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,hh | hh⟩ := gaussianCubePair_associated_sixth (gaussianMordell_odd_ordinate hy) hy
    · exact gaussianCube_signed_factor_thue hy (Or.inl rfl) hh
    · exact gaussianCube_signed_factor_thue hy (Or.inr rfl) hh
  · rintro ⟨a,b,h,hz⟩
    let U := a^3-3*a*b^2
    let V := 3*a^2*b-b^3
    have him : U+2*V=2 := by dsimp [U,V]; linarith only [h]
    have hid : (2*U-V)^2+(U+2*V)^2=5*(a^2+b^2)^3 := by dsimp [U,V]; ring
    refine ⟨2*U-V, ?_⟩
    rw [him, hz] at hid
    linarith only [hid]

end MathGacha
