import Gacha.ActivePrimeIndexEscape
import Gacha.FactorPrefilter
import Mathlib.Tactic

open Finset BigOperators

namespace MathGacha

/-- Prime divisors at a prime index occupy just two classes modulo `4p`.
This is the residue-class form of the already available multiplier-mod-four
classification in `MathGacha.primeFibDivisorCandidatePrefilterOfDivisor`. -/
theorem fibPrimeFactor_modFourP {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime)
    (hdiv : q ∣ Nat.fib p) :
    q ≡ 1 [MOD 4 * p] ∨ q ≡ 2 * p - 1 [MOD 4 * p] := by
  have hlocal := MathGacha.primeFibDivisorCandidatePrefilterOfDivisor hp hp5 hq hdiv
  rcases hlocal.2 with hplus | hminus
  · obtain ⟨k, hqform, _hclass, hkmod⟩ := hplus
    have hkEq : k = 4 * (k / 4) := by omega
    have hm : k * p = (4 * p) * (k / 4) := calc
      k * p = (4 * (k / 4)) * p := congrArg (· * p) hkEq
      _ = _ := by ring
    left
    rw [hqform, hm, Nat.modulus_mul_add_modEq_iff]
  · obtain ⟨k, hqform, _hclass, hkmod⟩ := hminus
    have hkEq : k = 4 * (k / 4) + 2 := by omega
    have hm : k * p = (4 * p) * (k / 4) + 2 * p := calc
      k * p = (4 * (k / 4) + 2) * p := congrArg (· * p) hkEq
      _ = _ := by ring
    have hq' : q = (4 * p) * (k / 4) + (2 * p - 1) := by omega
    right
    rw [hq', Nat.modulus_mul_add_modEq_iff]

/-- Odd-prime cutoffs retain exactly the residue-class candidate factors. -/
def residueClassPrimeCutoff (p Y : ℕ) : Finset ℕ :=
  (MathGacha.oddPrimesUpTo Y).filter
    (fun q => q ≡ 1 [MOD 4 * p] ∨ q ≡ 2 * p - 1 [MOD 4 * p])

/-- At every cutoff `Y`, the full active weight equals the product over only
the prime divisors in the two classes `1` and `2p-1` modulo `4p`. -/
theorem activeWeight_eq_two_residue_classes {p Y : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    MathGacha.activePrimeWeight (MathGacha.oddPrimesUpTo Y) (Nat.fib p) =
      MathGacha.activePrimeWeight (residueClassPrimeCutoff p Y) (Nat.fib p) := by
  classical
  unfold MathGacha.activePrimeWeight
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro q hq hqnot
  by_cases hdiv : q ∣ Nat.fib p
  · have hqprime : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hclass := fibPrimeFactor_modFourP hp hp5 hqprime hdiv
    have hmem : q ∈ residueClassPrimeCutoff p Y :=
      Finset.mem_filter.mpr ⟨hq, hclass⟩
    exact False.elim (hqnot hmem)
  · simp [hdiv]

end MathGacha
