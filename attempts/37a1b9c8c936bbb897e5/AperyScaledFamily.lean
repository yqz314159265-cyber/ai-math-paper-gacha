import AperyScaledCentral
import AperyScaledCoefficients
import AperyEisensteinCriterion

namespace AperyFamilies

/-- The unshifted Eisenstein test works at every index (p-1)p^r. -/
theorem aperyPoly_irreducible_scaled_prime_sub_one (p r : ℕ) (hp : p.Prime) :
    Irreducible (OeisA5258.aperyPoly ((p-1)*p^r)) := by
  let n := (p-1)*p^r
  have hn : 0 < n := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  have hcentral : 0 < (2*n).choose n := Nat.choose_pos (by omega)
  have hv : ((2*n).choose n).factorization p = 1 := by
    rw [Nat.factorization_def _ hp]
    exact AperyScaledCentral.central_choose_padicValNat_prime_sub_one_scale hp
  have hdiv : p ∣ (2*n).choose n := by
    have hle : 1 ≤ ((2*n).choose n).factorization p := by rw [hv]
    simpa using (hp.pow_dvd_iff_le_factorization hcentral.ne').2 hle
  have hnot : ¬p^2 ∣ (2*n).choose n := by
    intro h
    have hle := (hp.pow_dvd_iff_le_factorization hcentral.ne').1 h
    omega
  apply AperyCoeffStudy.aperyPoly_irreducible_of_prime_eisenstein p n hp hn
  · exact fun k hk hkn => AperyScaledCoefficients.aperyInt_scaled_interior_coeff_dvd hp hk hkn
  · rw [AperyCoeffStudy.aperyInt_coeff_at_n n]
    exact_mod_cast hdiv
  · rw [AperyCoeffStudy.aperyInt_coeff_at_n n]
    intro h
    apply hnot
    exact_mod_cast h

end AperyFamilies
