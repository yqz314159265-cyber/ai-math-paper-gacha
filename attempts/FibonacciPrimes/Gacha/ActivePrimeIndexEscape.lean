import Gacha.ActiveWeightMeanLimit
import Gacha.Sieve

namespace MathGacha

open Filter
open scoped Topology

/-- On prime indices, every fixed finite set of nontrivial factors eventually
disappears. Consequently its active-prime weight is exactly one. -/
theorem activePrimeWeight_eq_one_after_finite_prime_cutoff
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      activePrimeWeight s (Nat.fib p) = 1 := by
  obtain ⟨B, havoid⟩ := finite_factors_avoid_fib_prime_indices s
  refine ⟨B, ?_⟩
  intro p hlarge hp
  unfold activePrimeWeight
  apply Finset.prod_eq_one
  intro q hq
  have hnot : ¬ q ∣ Nat.fib p :=
    havoid p hlarge hp q hq (hs q hq).one_lt
  simp [hnot]

/-- For every fixed odd-prime cutoff, all sufficiently large prime-index
Fibonacci terms have active weight one. -/
theorem oddPrimeCutoffWeight_fib_eq_one_eventually (Y : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      activePrimeWeight (oddPrimesUpTo Y) (Nat.fib p) = 1 := by
  apply activePrimeWeight_eq_one_after_finite_prime_cutoff
  intro q hq
  exact (Finset.mem_filter.mp hq).2.1

/-- Fixed-cutoff escape on prime indices and decay of the complete-residue
mean are distinct conclusions, stated together for comparison. -/
theorem fixed_cutoff_escape_with_residue_mean (Y : ℕ) :
    (∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      activePrimeWeight (oddPrimesUpTo Y) (Nat.fib p) = 1) ∧
      Tendsto activeOddWeightMean atTop (𝓝 0) := by
  exact ⟨oddPrimeCutoffWeight_fib_eq_one_eventually Y,
    activeOddWeightMean_tendsto_zero⟩

end MathGacha
