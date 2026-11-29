import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
Algebraic reduction layer for Apéry-polynomial irreducibility.

When the coefficient argument shows that the mirror is Eisenstein at a
prime ideal, these lemmas transfer irreducibility back
to the original integral polynomial, then to Q[X] by Gauss's lemma.
-/

namespace AperySpecial

open Polynomial

/-- A unit constant coefficient makes a polynomial primitive over `ℤ`. -/
theorem primitive_of_unit_coeff_zero (f : ℤ[X])
    (h0 : IsUnit (f.coeff 0)) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  exact isUnit_of_dvd_unit ((Polynomial.C_dvd_iff_dvd_coeff r f).mp hr 0) h0

private theorem unit_factor_of_mirror_unit_left {f a b : ℤ[X]}
    (h0 : IsUnit (f.coeff 0)) (hab : f = a * b) (ha : IsUnit a.mirror) :
    IsUnit a := by
  have hdeg : a.natDegree = 0 := by
    rw [← a.mirror_natDegree]
    exact Polynomial.natDegree_eq_zero_of_isUnit ha
  have ha0 : IsUnit (a.coeff 0) := by
    have hprod : IsUnit ((a * b).coeff 0) := by
      simpa [hab] using h0
    rw [Polynomial.mul_coeff_zero] at hprod
    exact isUnit_of_mul_isUnit_left hprod
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr ha0

private theorem unit_factor_of_mirror_unit_right {f a b : ℤ[X]}
    (h0 : IsUnit (f.coeff 0)) (hab : f = a * b) (hb : IsUnit b.mirror) :
    IsUnit b := by
  have hdeg : b.natDegree = 0 := by
    rw [← b.mirror_natDegree]
    exact Polynomial.natDegree_eq_zero_of_isUnit hb
  have hb0 : IsUnit (b.coeff 0) := by
    have hprod : IsUnit ((a * b).coeff 0) := by
      simpa [hab] using h0
    rw [Polynomial.mul_coeff_zero] at hprod
    exact isUnit_of_mul_isUnit_right hprod
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr hb0

/-- Irreducibility of the mirror descends to the original polynomial when
its constant coefficient is a unit. -/
theorem irreducible_of_mirror_of_unit_coeff_zero {f : ℤ[X]}
    (h0 : IsUnit (f.coeff 0)) (hmirror : Irreducible f.mirror) :
    Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨c, hc, hcf⟩ := Polynomial.isUnit_iff.mp hunit
    have hmirrorUnit : IsUnit f.mirror := by
      rw [← hcf, Polynomial.mirror_C]
      exact Polynomial.isUnit_C.mpr hc
    exact hmirror.not_isUnit hmirrorUnit
  · intro a b hab
    have hfactor : f.mirror = a.mirror * b.mirror := by
      rw [hab, Polynomial.mirror_mul_of_domain]
    rcases hmirror.isUnit_or_isUnit hfactor with ha | hb
    · exact Or.inl (unit_factor_of_mirror_unit_left h0 hab ha)
    · exact Or.inr (unit_factor_of_mirror_unit_right h0 hab hb)

/-- If the mirror is Eisenstein at `(p)`, then the original primitive integer
polynomial and its rational image are irreducible.  The explicit hypotheses
separate the coefficient combinatorics (monicity/Eisenstein) from this
reusable algebraic bridge. -/
theorem irreducible_map_cast_of_mirror_eisenstein (f : ℤ[X]) (p : ℤ)
    (hp : Prime p) (h0 : IsUnit (f.coeff 0))
    (hmonic : f.mirror.Monic)
    (hpos : 0 < f.mirror.natDegree)
    (hE : f.mirror.IsEisensteinAt (Ideal.span ({p} : Set ℤ))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hprime : (Ideal.span ({p} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hmirror : Irreducible f.mirror :=
    hE.irreducible hprime hmonic.isPrimitive hpos
  have hint : Irreducible f := irreducible_of_mirror_of_unit_coeff_zero h0 hmirror
  have hprim : f.IsPrimitive := primitive_of_unit_coeff_zero f h0
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hint

/-- Translation of the variable by a rational constant is a polynomial-ring
automorphism, so it preserves irreducibility. -/
theorem irreducible_comp_X_add_C_iff (f : ℚ[X]) (c : ℚ) :
    Irreducible (f.comp (X + C c)) ↔ Irreducible f := by
  simpa [Polynomial.comp_eq_aeval] using (show Irreducible ((Polynomial.algEquivAevalXAddC c) f) ↔ Irreducible f from MulEquiv.irreducible_iff _)

/-- With nonzero constant coefficient, polynomial mirror is the ordinary
reverse. -/
theorem mirror_eq_reverse_of_constantCoeff_ne_zero {R : Type*} [Semiring R]
    (f : R[X]) (h : f.constantCoeff ≠ 0) : f.mirror = f.reverse := by
  rw [Polynomial.mirror,
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero h,
    pow_zero, mul_one]

end AperySpecial
