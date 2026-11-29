import AperyCoeff
import TranslatedCriterion
import AperyMirrorBridge
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic

/-!
An algebraic translation-Eisenstein bridge. Coefficient congruences for the
Apéry polynomials are deliberately kept as hypotheses: this module only
converts them into irreducibility.
-/

open Polynomial

namespace AperyCoeffStudy

/-- A monic integer polynomial is irreducible when shifting by `-2` gives a
polynomial whose reduction modulo a prime is a pure power of `X`, while its
constant coefficient is not divisible by the prime square. -/
theorem irreducible_of_shifted_mod_eq_X_pow
    {p : ℕ} (hp : p.Prime) (R : ℤ[X]) (hmonic : R.Monic)
    (hpos : 0 < R.natDegree)
    (hred : Polynomial.map (Int.castRingHom (ZMod p))
      (R.comp (X - C (2 : ℤ))) = X ^ R.natDegree)
    (hnotSq : ¬ (p : ℤ) ^ 2 ∣ R.eval (-2)) : Irreducible R := by
  let T : ℤ[X] := R.comp (X - C (2 : ℤ))
  let P : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPprime : P.IsPrime := by
    change (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime
    exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 hpInt
  have hTmonic : T.Monic := by
    dsimp [T]
    exact hmonic.comp_X_sub_C 2
  have hTdegree : T.natDegree = R.natDegree := by
    dsimp [T]
    have hmul : R.leadingCoeff * (X - C (2 : ℤ)).leadingCoeff ^ R.natDegree ≠ 0 := by
      rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_X_sub_C, one_pow, one_mul]
      exact one_ne_zero
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul, Polynomial.natDegree_X_sub_C, Nat.mul_one]
  have hTconstant : T.coeff 0 = R.eval (-2) := by
    dsimp [T]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  have hcoeff (i : ℕ) (hi : i < T.natDegree) : T.coeff i ∈ P := by
    have hiR : i < R.natDegree := by simpa [hTdegree] using hi
    have heq := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) hred
    have hzero : (T.coeff i : ZMod p) = 0 := by
      change ((T.map (Int.castRingHom (ZMod p))).coeff i) = (X ^ R.natDegree : Polynomial (ZMod p)).coeff i at heq
      simpa only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_X_pow, if_neg hiR.ne] using heq
    have hdiv : (p : ℤ) ∣ T.coeff i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (T.coeff i) p).mp hzero
    exact Ideal.mem_span_singleton.mpr hdiv
  have hnotMem : T.coeff 0 ∉ P ^ 2 := by
    intro hmem
    apply hnotSq
    have hmem' : T.coeff 0 ∈ Ideal.span ({(p : ℤ) ^ 2} : Set ℤ) := by
      simpa [P, Ideal.span_singleton_pow] using hmem
    rw [Ideal.mem_span_singleton] at hmem'
    simpa [hTconstant] using hmem'
  have hE : T.IsEisensteinAt P :=
    hTmonic.isEisensteinAt_of_mem_of_notMem hPprime.ne_top
      (fun {i} hi => hcoeff i hi) hnotMem
  have hTirr : Irreducible T := hE.irreducible hPprime hTmonic.isPrimitive (by
    rw [hTdegree]
    exact hpos)
  have htranslate :
      (Polynomial.algEquivAevalXAddC (-2 : ℤ)) R = T := by
    rw [Polynomial.algEquivAevalXAddC_apply]
    change R.comp (X + C (-2 : ℤ)) = R.comp (X - C (2 : ℤ))
    rw [map_neg, sub_eq_add_neg]
  have himage : Irreducible ((Polynomial.algEquivAevalXAddC (-2 : ℤ)) R) := by
    simpa [htranslate] using hTirr
  exact (MulEquiv.irreducible_iff _).mp himage

/-- Translation-Eisenstein input for the reciprocal integer Apéry polynomial
implies irreducibility of the original rational Apéry polynomial. The
coefficient-side proof supplies `hred`; this theorem handles the translation,
the reciprocal, and the passage from `ℤ[X]` to `ℚ[X]`. -/
theorem aperyPoly_irreducible_of_reciprocal_shifted_eisenstein
    (p r n : ℕ) (hp : p.Prime) (hn : n = p ^ r) (hnpos : 0 < n)
    (hred : Polynomial.map (Int.castRingHom (ZMod p)) (aperyReciprocalInt n) =
      X ^ n + C (2 : ZMod p))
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
  have htranslated :=
    aperyReciprocal_map_comp_X_sub_two hp hn hred
  have hred' : Polynomial.map (Int.castRingHom (ZMod p))
      ((aperyReciprocalInt n).comp (X - C (2 : ℤ))) =
        X ^ (aperyReciprocalInt n).natDegree := by
    have hcast :
        Polynomial.map (Int.castRingHom (ZMod p))
            ((aperyReciprocalInt n).comp (X - C (2 : ℤ))) =
          (Polynomial.map (Int.castRingHom (ZMod p)) (aperyReciprocalInt n)).comp
            (X - C (2 : ZMod p)) := by
      rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_ofNat]
    rw [hcast, hRdegree]
    exact htranslated
  have hRirr : Irreducible (aperyReciprocalInt n) :=
    irreducible_of_shifted_mod_eq_X_pow hp (aperyReciprocalInt n)
      hRmonic (by rw [hRdegree]; exact hnpos) hred' hnotSq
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

end AperyCoeffStudy
