import AperyCoeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
The reciprocal Apéry polynomial is reduced modulo `p` first. This module
isolates the translation step conditionally on that coefficient reduction;
the separate coefficient lemma can establish the condition for a chosen
prime-power index without duplicating the polynomial definition here.
-/

open Polynomial

namespace AperyCoeffStudy

/-- Reciprocal of the integer Apéry polynomial, i.e. the polynomial obtained
by reversing its coefficients through its natural degree. -/
noncomputable def aperyReciprocalInt (n : ℕ) : ℤ[X] := (aperyInt n).reverse

/-- In characteristic `p`, translating `X^p^r + 2` by `X ↦ X-2` gives `X^p^r`.
The Frobenius power identity is `sub_pow_char_pow`; `ZMod.pow_card_pow` fixes
the constant term under the same prime-power exponent. -/
theorem shift_X_pow_add_two_mod_prime (p r : ℕ) (hp : p.Prime) :
    ((X ^ (p ^ r) + C (2 : ZMod p)).comp (X - C (2 : ZMod p))) =
      X ^ (p ^ r) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.add_comp, Polynomial.X_pow_comp, Polynomial.C_comp]
  have hfresh : (X - C (2 : ZMod p)) ^ (p ^ r) =
      X ^ (p ^ r) - C ((2 : ZMod p) ^ (p ^ r)) := by
    simpa only [Polynomial.C_pow] using
      (sub_pow_char_pow (p := p) (x := (X : (ZMod p)[X])) (y := C (2 : ZMod p)) (n := r))
  rw [hfresh, ZMod.pow_card_pow]
  simp

/-- Conditional translation theorem for the actual reciprocal Apéry
polynomial. The sole extra input is its coefficient reduction modulo `p`:
`R mod p = X^n + 2`. -/
theorem aperyReciprocal_map_comp_X_sub_two
    {p r n : ℕ} (hp : p.Prime) (hn : n = p ^ r)
    (hred : Polynomial.map (Int.castRingHom (ZMod p)) (aperyReciprocalInt n) =
      X ^ n + C (2 : ZMod p)) :
    (Polynomial.map (Int.castRingHom (ZMod p)) (aperyReciprocalInt n)).comp
      (X - C (2 : ZMod p)) = X ^ n := by
  rw [hred, hn]
  exact shift_X_pow_add_two_mod_prime p r hp

/-- Generic form, useful before specializing to Apéry coefficients. -/
theorem map_comp_X_sub_two_of_primePower_reduction
    {p r n : ℕ} (hp : p.Prime) (hn : n = p ^ r) (R : ℤ[X])
    (hred : Polynomial.map (Int.castRingHom (ZMod p)) R =
      X ^ n + C (2 : ZMod p)) :
    (Polynomial.map (Int.castRingHom (ZMod p)) R).comp
      (X - C (2 : ZMod p)) = X ^ n := by
  rw [hred, hn]
  exact shift_X_pow_add_two_mod_prime p r hp

end AperyCoeffStudy
