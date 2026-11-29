import RabinCriterion
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
The full sufficient direction of Rabin's irreducibility test over a finite field.
The computational layer supplies the divisibility and coprimality hypotheses;
this theorem turns them into kernel-checked irreducibility.
-/

namespace AperyFiniteFieldStudy

open Polynomial

/-- Rabin sufficient criterion. If a monic degree-`n` polynomial divides
`X^(q^n)-X`, and is coprime to each `X^(q^(n/r))-X` for prime `r | n`,
then it is irreducible. -/
theorem irreducible_of_rabin_conditions
    {K : Type*} [Field K] [Finite K]
    (f : K[X]) (n : ℕ)
    (hmonic : f.Monic)
    (hn : 0 < n)
    (hdeg : f.natDegree = n)
    (hmain : f ∣ X ^ (Nat.card K ^ n) - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ n →
      IsCoprime f (X ^ (Nat.card K ^ (n / r)) - X)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := hmonic.ne_zero
  have hfun : ¬ IsUnit f := by
    intro hu
    have hdeg0 := natDegree_eq_zero_of_isUnit hu
    omega
  rw [Polynomial.irreducible_iff_degree_lt f hf0 hfun]
  intro q hqdeg hqf
  by_contra hqunit
  have hq0 : q ≠ 0 := by
    intro hqz
    subst q
    have hfEq : f = 0 := by simpa using hqf
    exact hf0 hfEq
  obtain ⟨g, hgirr, hgq⟩ := WfDvdMonoid.exists_irreducible_factor hqunit hq0
  have hgf : g ∣ f := dvd_trans hgq hqf
  have hgn : g.natDegree ∣ n :=
    irredFactor_degree_dvd_of_main_frobenius f g n hgf hmain hgirr
  have hg_le_q : g.natDegree ≤ q.natDegree := natDegree_le_of_dvd hgq hq0
  have hqdeg_nat : q.natDegree ≤ n / 2 := by
    have h := hqdeg
    rw [degree_eq_natDegree hq0, hdeg] at h
    exact_mod_cast h
  have hgn_lt : g.natDegree < n := by
    calc
      g.natDegree ≤ q.natDegree := hg_le_q
      _ ≤ n / 2 := hqdeg_nat
      _ < n := Nat.div_lt_self hn (by norm_num)
  obtain ⟨r, hr, hrn, hgn_small⟩ :=
    exists_prime_factor_quotient hgn hgirr.natDegree_pos hgn_lt
  exact irredFactor_degree_not_dvd_of_frobenius_coprime
    f g (n / r) hgf (hcop r hr hrn) hgirr hgn_small

end AperyFiniteFieldStudy
