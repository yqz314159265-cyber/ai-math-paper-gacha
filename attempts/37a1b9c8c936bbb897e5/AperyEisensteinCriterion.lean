import AperyCoeff
import AperyMirrorBridge
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic

/-!
Application of the mirror/Eisenstein/Gauss bridge to the integer Apéry
polynomial.  The divisibility hypotheses are the exact coefficient-side input
needed for an Eisenstein proof of its mirror.
-/

namespace AperyCoeffStudy

open Polynomial

/-- The mirror of the integer Apéry polynomial reverses the Apéry coefficients.
The constant coefficient of `aperyInt` is one, so its trailing degree is zero. -/
theorem aperyInt_mirror_coeff (n j : ℕ) (hj : j ≤ n) :
    (aperyInt n).mirror.coeff j = (aperyInt n).coeff (n - j) := by
  rw [Polynomial.coeff_mirror]
  have htr : (aperyInt n).natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simp [Polynomial.constantCoeff, aperyInt_constantCoeff]
  rw [aperyInt_natDegree, htr, Nat.add_zero, Polynomial.revAt_le hj]

/-- For a prime `p`, Eisenstein divisibility of the nonconstant Apéry
coefficients and the exact p-adic order one of the leading coefficient imply
irreducibility over `ℚ`. -/
theorem aperyPoly_irreducible_of_prime_eisenstein (p n : ℕ)
    (hp : Nat.Prime p) (hn : 0 < n)
    (hdiv : ∀ k, 0 < k → k < n →
      (p : ℤ) ∣ (aperyInt n).coeff k)
    (hcentral : (p : ℤ) ∣ (aperyInt n).coeff n)
    (hcentral_sq : ¬ (p : ℤ) ^ 2 ∣ (aperyInt n).coeff n) :
    Irreducible (aperyPoly n) := by
  let P : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPprime : P.IsPrime := by
    change (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime
    exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 hpInt
  have hzero : IsUnit ((aperyInt n).coeff 0) := by
    rw [aperyInt_constantCoeff]
    exact isUnit_one
  have htr : (aperyInt n).natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simp [Polynomial.constantCoeff, aperyInt_constantCoeff]
  have hmonic : (aperyInt n).mirror.Monic := by
    change (aperyInt n).mirror.leadingCoeff = 1
    rw [Polynomial.mirror_leadingCoeff, Polynomial.trailingCoeff, htr]
    exact aperyInt_constantCoeff n
  have hpos : 0 < (aperyInt n).mirror.natDegree := by
    rw [Polynomial.mirror_natDegree, aperyInt_natDegree]
    exact hn
  have hE : (aperyInt n).mirror.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · change (aperyInt n).mirror.leadingCoeff ∉ P
      rw [hmonic]
      intro hmem
      have hdInt : (p : ℤ) ∣ (1 : ℤ) := Ideal.mem_span_singleton.mp hmem
      have hdNat : p ∣ 1 := by exact_mod_cast hdInt
      exact hp.ne_one (Nat.dvd_one.mp hdNat)
    · intro j hj
      have hjn : j < n := by
        rw [Polynomial.mirror_natDegree, aperyInt_natDegree] at hj
        exact hj
      rw [aperyInt_mirror_coeff n j (Nat.le_of_lt hjn)]
      by_cases hj0 : j = 0
      · subst j
        simpa [Nat.sub_zero] using Ideal.mem_span_singleton.mpr hcentral
      · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
        have hkn : 0 < n - j := by omega
        have hklt : n - j < n := by omega
        exact Ideal.mem_span_singleton.mpr (hdiv (n - j) hkn hklt)
    · intro hmem
      rw [aperyInt_mirror_coeff n 0 (Nat.zero_le n)] at hmem
      have hmem' : (aperyInt n).coeff n ∈
          Ideal.span ({(p : ℤ) ^ 2} : Set ℤ) := by
        simpa [P, Ideal.span_singleton_pow] using hmem
      exact hcentral_sq (Ideal.mem_span_singleton.mp hmem')
  have hirr : Irreducible ((aperyInt n).map (Int.castRingHom ℚ)) :=
    AperySpecial.irreducible_map_cast_of_mirror_eisenstein
      (aperyInt n) (p : ℤ) hpInt hzero hmonic hpos (by simpa [P] using hE)
  rw [map_aperyInt n] at hirr
  exact hirr

end AperyCoeffStudy
