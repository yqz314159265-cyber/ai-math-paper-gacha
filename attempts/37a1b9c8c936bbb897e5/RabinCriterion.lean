import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Div

/-!
Reusable finite-field factor-degree lemmas for the Rabin irreducibility criterion.

For a finite field K, an irreducible factor g divides X^(q^m)-X exactly when
its degree divides m. This file exposes the two small consequences needed by a
Rabin certificate: a factor of f has degree dividing the main exponent, and a
factor whose degree divides a checked smaller exponent contradicts coprimality.
-/

namespace AperyFiniteFieldStudy

open Polynomial

/-- An irreducible factor of `f` has degree dividing the main Frobenius exponent
whenever `f` divides `X^(q^n)-X`. -/
theorem irredFactor_degree_dvd_of_main_frobenius
    {K : Type*} [Field K] [Finite K]
    (f g : K[X]) (n : ℕ)
    (hgf : g ∣ f)
    (hmain : f ∣ X ^ (Nat.card K ^ n) - X)
    (hg : Irreducible g) :
    g.natDegree ∣ n := by
  apply (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).2
  exact dvd_trans hgf hmain

/-- An irreducible factor of `f` cannot have degree dividing a Frobenius
exponent for which `f` has already been certified coprime to `X^(q^m)-X`. -/
theorem irredFactor_degree_not_dvd_of_frobenius_coprime
    {K : Type*} [Field K] [Finite K]
    (f g : K[X]) (m : ℕ)
    (hgf : g ∣ f)
    (hcop : IsCoprime f (X ^ (Nat.card K ^ m) - X))
    (hg : Irreducible g)
    (hdeg : g.natDegree ∣ m) :
    False := by
  have hsmall : g ∣ X ^ (Nat.card K ^ m) - X :=
    (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)).1 hdeg
  exact hg.not_isUnit (hcop.isUnit_of_dvd' hgf hsmall)

/-- A proper positive divisor `d` of `n` divides `n/r` for some prime
`r` dividing `n`. This is the number-theoretic step in Rabin's criterion. -/
theorem exists_prime_factor_quotient
    {d n : ℕ} (hd : d ∣ n) (_hdpos : 0 < d) (hlt : d < n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ d ∣ n / r := by
  have hquot : n / d ≠ 1 := by
    intro heq
    have hmul := Nat.mul_div_cancel' hd
    rw [heq, mul_one] at hmul
    omega
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd hquot
  have heq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hrn : r ∣ n := by
    rw [heq]
    simpa [mul_comm] using dvd_mul_of_dvd_right hrs d
  refine ⟨r, hr, hrn, ?_⟩
  apply (Nat.dvd_div_iff_mul_dvd hrn).2
  rw [heq]
  simpa only [Nat.mul_comm d r] using Nat.mul_dvd_mul_left d hrs

end AperyFiniteFieldStudy
