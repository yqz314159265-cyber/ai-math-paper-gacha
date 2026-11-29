import Gacha.LogRoughIndices

open Filter Topology Finset

namespace MathGacha

def badFibPrimePrefix (K X : ℕ) := (range (X+1)).filter
  (fun p => p.Prime ∧ (Nat.fib p).minFac≤K*p)
def goodFibPrimePrefix (K X : ℕ) := (range (X+1)).filter
  (fun p => p.Prime ∧ K*p<(Nat.fib p).minFac)

theorem allPrimeFibPrefixes (K X : ℕ) :
    (goodFibPrimePrefix K X).card + (badFibPrimePrefix K X).card = X.primeCounting := by
  let P := (range (X+1)).filter Nat.Prime
  have hs : goodFibPrimePrefix K X∪badFibPrimePrefix K X=P := by
    ext p
    by_cases hh : K*p<(Nat.fib p).minFac
    · simp [goodFibPrimePrefix,badFibPrimePrefix,P,hh,hh.not_ge]
    · simp [goodFibPrimePrefix,badFibPrimePrefix,P,hh,Nat.le_of_not_gt hh]
  have hd : Disjoint (goodFibPrimePrefix K X) (badFibPrimePrefix K X) := by
    apply disjoint_left.mpr
    intro p hg hb
    exact ((mem_filter.mp hg).2.2).not_ge (mem_filter.mp hb).2.2
  rw [← card_union_of_disjoint hd,hs]
  exact (Nat.count_eq_card_filter_range (p:=Nat.Prime) _).symm

theorem fullPrefixBad_card_le (K X U : ℕ) :
    (badFibPrimePrefix K X).card ≤ (smallFactorIndices X U K).card + (max U 5+1) := by
  have hsub : badFibPrimePrefix K X ⊆ smallFactorIndices X U K∪range (max U 5+1) := by
    intro p hp
    obtain ⟨hX,hh,hf⟩ := mem_filter.mp hp
    by_cases h : max U 5<p
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,by omega,by omega,hh,hf⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  simpa only [card_range] using (card_le_card hsub).trans (card_union_le ..)

/-- Uniform finite unweighted prefix estimate, including the small primes. -/
theorem allPrimeBadCount_le {U X K : ℕ} (hU : 5≤U) :
    ((badFibPrimePrefix K X).card:ℝ) ≤
    8*Real.exp 6*(K:ℝ)*((X:ℝ)+1)/(Real.log (U+1:ℕ))^2 + 2*K*finitePairError (U^2) + (U+1:ℕ) := by
  have hh := fullPrefixBad_card_le K X U
  rw [max_eq_left hU] at hh
  apply (show ((badFibPrimePrefix K X).card:ℝ)≤((smallFactorIndices X U K).card:ℝ)+(U+1:ℕ) by exact_mod_cast hh).trans
  exact add_le_add_left (logSieveBadIndexCount X U K (by omega)) _

end MathGacha
