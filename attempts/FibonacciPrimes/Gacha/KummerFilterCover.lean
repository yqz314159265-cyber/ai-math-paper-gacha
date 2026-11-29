import Gacha.FactorPrefilter
import Gacha.PrimeIndexCounts

namespace MathGacha

/-- Prime-pair candidates at slope k that survive all selected rank tests.
Indices are counted once per slope, even if both signs are tested. -/
noncomputable def testedFibSlope (S : Finset ℕ) (k X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun p => 5<p ∧ p.Prime ∧ ∃ q : ℕ,
    q.Prime ∧ q%4=1 ∧
      ((q=k*p+1 ∧ (q%5=1 ∨ q%5=4)) ∨ (q+1=k*p ∧ (q%5=2 ∨ q%5=3))) ∧
      ∀ r∈S, r∣k → q ∣ Nat.fib ((k/r)*p)

/-- For arbitrary sets of tests, every bad prime index above 5 appears in
at least one of the tested slope counts. -/
theorem testedFibSlopeCover (S : Finset ℕ) (X K : ℕ) :
    (badFibPrimePrefix K X).card ≤ 6+∑ k ∈ Finset.Icc 1 K, (testedFibSlope S k X).card := by
  classical
  have hsub : badFibPrimePrefix K X ⊆
      Finset.range 6 ∪ (Finset.Icc 1 K).biUnion (fun k => testedFibSlope S k X) := by
    intro p hp
    obtain ⟨hx,hp,hsmall⟩ := Finset.mem_filter.mp hp
    by_cases h : 5<p
    · let q := (Nat.fib p).minFac
      have hbig := Nat.le_fib_self (show 5≤p by omega)
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hd : q ∣ Nat.fib p := Nat.minFac_dvd _
      obtain ⟨k,hk1,hkK,hform⟩ := divisorProgressionUpTo hp h hq hd hsmall
      have hq0 := hq.pos
      have hqbound := fibLeastFactorLinearBound hp h hq hd
      have hshape : q=k*p+1 ∨ q+1=k*p := by omega
      obtain ⟨hfour,halign⟩ := primeFibDivisorCandidatePrefilter hp h hq (by omega) hshape hd
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨k,Finset.mem_Icc.mpr ⟨hk1,hkK⟩,Finset.mem_filter.mpr ⟨hx,h,hp,q,hq,hfour,halign,?_⟩⟩
      intro r _ _
      exact hd.trans (Nat.fib_dvd _ _ (dvd_mul_left _ _))
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_union_le ..).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ = _ := by rw [Finset.card_range]

end MathGacha
