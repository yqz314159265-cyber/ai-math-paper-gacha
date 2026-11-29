import TranslatedEisenstein

open Polynomial
namespace AperyCoeffStudy

/-- A translated reduction for an arbitrary positive index combines directly
with its integer constant-term certificate. -/
theorem irreducible_of_translated_reciprocal {p n : ℕ} (hp : p.Prime) (hnpos : 0 < n)
    (hred : Polynomial.map (Int.castRingHom (ZMod p))
       ((aperyReciprocalInt n).comp (X - C (2 : ℤ))) = X ^ n)
    (hnotSq : ¬ (p : ℤ) ^ 2 ∣ (aperyReciprocalInt n).eval (-2)) :
    Irreducible (aperyPoly n) := by
  have htr : (aperyInt n).natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simp [Polynomial.constantCoeff, aperyInt_constantCoeff]
  have hmirrorEq : (aperyInt n).mirror = aperyReciprocalInt n := by
    unfold aperyReciprocalInt
    exact AperySpecial.mirror_eq_reverse_of_constantCoeff_ne_zero
      (aperyInt n) (by simp [Polynomial.constantCoeff, aperyInt_constantCoeff])
  have hRmonic : (aperyReciprocalInt n).Monic := by
    change (aperyInt n).reverse.Monic
    change (aperyInt n).reverse.leadingCoeff = 1
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htr]
    exact aperyInt_constantCoeff n
  have hRdegree : (aperyReciprocalInt n).natDegree = n := by
    rw [aperyReciprocalInt, Polynomial.reverse_natDegree,
      aperyInt_natDegree, htr, Nat.sub_zero]
  have hRirr : Irreducible (aperyReciprocalInt n) :=
    irreducible_of_shifted_mod_eq_X_pow hp (aperyReciprocalInt n)
      hRmonic (by rw [hRdegree]; exact hnpos) (by simpa only [hRdegree] using hred) hnotSq
  have h0unit : IsUnit ((aperyInt n).coeff 0) := by
    rw [aperyInt_constantCoeff]
    exact isUnit_one
  have hmirrorIrr : Irreducible (aperyInt n).mirror := by
    rw [hmirrorEq]
    exact hRirr
  have hint : Irreducible (aperyInt n) :=
    AperySpecial.irreducible_of_mirror_of_unit_coeff_zero h0unit hmirrorIrr
  have hprimitive : (aperyInt n).IsPrimitive :=
    AperySpecial.primitive_of_unit_coeff_zero (aperyInt n) h0unit
  have hq : Irreducible ((aperyInt n).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprimitive).mp hint
  rw [map_aperyInt n] at hq
  exact hq


/-- A constant congruent to -18p modulo p² has exactly one factor of p
for primes p at least five. -/
theorem successor_not_square_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {v : ℤ}
    (hcon : (p : ℤ)^2 ∣ v + 18*(p : ℤ)) : ¬ (p : ℤ)^2 ∣ v := by
  intro hv
  have h18 : (p : ℤ)^2 ∣ (p : ℤ)*18 := by
    have both := dvd_sub hcon hv
    have eqv : v + 18 * (p : ℤ) - v = (p : ℤ) * 18 := by ring
    rw [eqv] at both
    exact both
  obtain ⟨k, hk⟩ := h18
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : (p : ℤ) ∣ 18 := by
    refine ⟨k, mul_left_cancel₀ hP ?_⟩
    calc
      (p : ℤ)*18 = (p : ℤ)^2*k := hk
      _ = (p : ℤ)*((p : ℤ)*k) := by ring
  have hNat : p ∣ 18 := by exact_mod_cast hdiv
  have hbound : p ≤ 18 := Nat.le_of_dvd (by decide) hNat
  interval_cases p <;> norm_num at *

/-- Final algebraic step for the successor-of-prime family. -/
theorem successor_irreducible_of_two_certificates {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hred : Polynomial.map (Int.castRingHom (ZMod p))
       ((aperyReciprocalInt (p+1)).comp (X - C (2 : ℤ))) = X ^ (p+1))
    (hcon : (p : ℤ)^2 ∣ (aperyReciprocalInt (p+1)).eval (-2) + 18*(p : ℤ)) :
    Irreducible (aperyPoly (p+1)) :=
  irreducible_of_translated_reciprocal hp (by omega) hred (successor_not_square_dvd hp hp5 hcon)

end AperyCoeffStudy
