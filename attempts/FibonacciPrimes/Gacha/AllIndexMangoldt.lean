import Gacha.CompositePowerEven
import Gacha.CompositePowerOdd
import Gacha.OddFibSquares
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic

open ArithmeticFunction
open Filter

namespace MathGacha

/-- Past index six, no composite index contributes a prime-power Fibonacci value. -/
theorem vonMangoldt_fib_eq_zero_of_composite {n : ℕ} (hn : 6 < n) (hc : ¬ n.Prime) :
    vonMangoldt (Nat.fib n) = 0 := by
  have hnot : ¬ IsPrimePow (Nat.fib n) := by
    rcases Nat.even_or_odd n with he | ho
    · exact evenCompositeFibNotPrimePow hn he
    · exact oddCompositeFibNotPrimePow hn ho hc
  simp [vonMangoldt_apply, hnot]

/-- Mangoldt weight over all indices greater than six. -/
noncomputable def allIndexMangoldtPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => 6 < n), vonMangoldt (Nat.fib n)

/-- The same prefix, with the composite indices explicitly assigned weight zero. -/
noncomputable def primeIndexMangoldtPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => 6 < n),
    if n.Prime then vonMangoldt (Nat.fib n) else 0

/-- Composite indices contribute no Mangoldt weight beyond the finite exceptional range. -/
theorem allIndexMangoldtPrefix_eq_primeIndexMangoldtPrefix (N : ℕ) :
    allIndexMangoldtPrefix N = primeIndexMangoldtPrefix N := by
  classical
  unfold allIndexMangoldtPrefix primeIndexMangoldtPrefix
  apply Finset.sum_congr rfl
  intro n hn
  have hn6 : 6 < n := (Finset.mem_filter.mp hn).2
  by_cases hp : n.Prime
  · simp [hp]
  · simp [hp, vonMangoldt_fib_eq_zero_of_composite hn6 hp]

/-- Positive excess over the one-third Mangoldt threshold, restricted to indices > 6. -/
noncomputable def fibTripleExcess (n : ℕ) : ℝ :=
  if 6 < n then max (3 * vonMangoldt (Nat.fib n) - Real.log (Nat.fib n)) 0 else 0

/-- Finite all-index prefix sum of the positive triple-threshold excess. -/
noncomputable def fibTripleExcessPrefix (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, fibTripleExcess n

/-- The triple-excess prefixes are unbounded above. -/
def FibTripleExcessUnbounded : Prop :=
  ∀ C : ℝ, ∃ N : ℕ, C < fibTripleExcessPrefix N

theorem fibTripleExcess_nonneg (n : ℕ) : 0 ≤ fibTripleExcess n := by
  unfold fibTripleExcess
  split_ifs <;> simp

theorem fibTripleExcess_eq_zero_of_composite {n : ℕ} (hn : 6 < n)
    (hc : ¬ n.Prime) : fibTripleExcess n = 0 := by
  have hMangoldt := vonMangoldt_fib_eq_zero_of_composite hn hc
  have hfib : 1 < Nat.fib n := by
    have hle := Nat.le_fib_self (by omega : 5 ≤ n)
    omega
  have hlog : 0 < Real.log (Nat.fib n) := Real.log_pos (by exact_mod_cast hfib)
  have harg : 3 * (0 : ℝ) - Real.log (Nat.fib n) ≤ 0 := by linarith
  unfold fibTripleExcess
  simp only [if_pos hn]
  rw [hMangoldt, max_eq_right harg]

/-- A positive summand occurs exactly at a prime index whose Fibonacci value is prime. -/
theorem fibTripleExcess_pos_iff {n : ℕ} (hn : 6 < n) :
    0 < fibTripleExcess n ↔ n.Prime ∧ (Nat.fib n).Prime := by
  rw [show fibTripleExcess n =
      max (3 * vonMangoldt (Nat.fib n) - Real.log (Nat.fib n)) 0 by
        simp [fibTripleExcess, hn]]
  by_cases hp : n.Prime
  · have hcrit := primeIndexTripleMangoldt hp (by omega)
    simp only [lt_max_iff, sub_pos]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨hp, hcrit.mpr h⟩
      · norm_num at h
    · rintro ⟨_, hf⟩
      exact Or.inl (hcrit.mp hf)
  · have hMangoldt := vonMangoldt_fib_eq_zero_of_composite hn hp
    have hfib : 1 < Nat.fib n := by
      have hle := Nat.le_fib_self (by omega : 5 ≤ n)
      omega
    have hlog : 0 < Real.log (Nat.fib n) := Real.log_pos (by exact_mod_cast hfib)
    have harg : 3 * (0 : ℝ) - Real.log (Nat.fib n) ≤ 0 := by linarith
    rw [hMangoldt]
    rw [max_eq_right harg]
    simp [hp]

theorem fibTripleExcess_eq_two_log_of_primeValue {n : ℕ} (hn : 6 < n)
    (hf : (Nat.fib n).Prime) :
    fibTripleExcess n = 2 * Real.log (Nat.fib n) := by
  have hMangoldt := vonMangoldt_apply_prime hf
  have hfib : 1 < Nat.fib n := by
    have hle := Nat.le_fib_self (by omega : 5 ≤ n)
    omega
  have hlog : 0 < Real.log (Nat.fib n) := Real.log_pos (by exact_mod_cast hfib)
  rw [show fibTripleExcess n =
      max (3 * vonMangoldt (Nat.fib n) - Real.log (Nat.fib n)) 0 by
        simp [fibTripleExcess, hn], hMangoldt]
  have hsub : 3 * Real.log (Nat.fib n) - Real.log (Nat.fib n) =
      2 * Real.log (Nat.fib n) := by ring
  rw [hsub, max_eq_left (by positivity : 0 ≤ 2 * Real.log (Nat.fib n))]

theorem originalIffFibTripleExcessUnbounded :
    Original ↔ FibTripleExcessUnbounded := by
  classical
  rw [originalIffUnboundedPrimeIndices]
  constructor
  · intro h C
    have hlog : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
      (hlog.eventually_gt_atTop (C / 2))
    obtain ⟨p, hpB, hp, hf⟩ := h (max B 6)
    have hlarge : 2 * Real.log (Nat.fib p) > C := by
      have hlogp : C / 2 < Real.log (p : ℝ) := hB p (by omega)
      have hpfib : p ≤ Nat.fib p := Nat.le_fib_self (by omega : 5 ≤ p)
      have hlogmono : Real.log (p : ℝ) ≤ Real.log (Nat.fib p) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        apply Real.log_le_log hp_pos
        exact_mod_cast hpfib
      nlinarith
    have hterm := fibTripleExcess_eq_two_log_of_primeValue (by omega) hf
    have hmem : p ∈ Finset.range (p+1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (s := Finset.range (p+1)) (f := fibTripleExcess)
      (fun i hi => fibTripleExcess_nonneg i) hmem
    refine ⟨p+1, ?_⟩
    rw [hterm] at hsingle
    exact lt_of_lt_of_le hlarge hsingle
  · intro h B
    by_contra hnot
    push Not at hnot
    have hzero : ∀ n > B, fibTripleExcess n = 0 := by
      intro n hn
      by_cases hn6 : 6 < n
      · by_contra hne
        have hpos : 0 < fibTripleExcess n := by
          have hnonneg := fibTripleExcess_nonneg n
          exact lt_of_le_of_ne hnonneg (Ne.symm hne)
        rcases (fibTripleExcess_pos_iff hn6).mp hpos with ⟨hnprime, hfprime⟩
        exact hnot n hn hnprime hfprime
      · simp [fibTripleExcess, hn6]
    obtain ⟨N, hN⟩ := h (fibTripleExcessPrefix (B+1))
    have hle : fibTripleExcessPrefix N ≤ fibTripleExcessPrefix (B+1) := by
      unfold fibTripleExcessPrefix
      let t := (Finset.range N).filter (fun n => n ≤ B)
      have heq : (∑ n ∈ Finset.range N, fibTripleExcess n) =
          ∑ n ∈ t, fibTripleExcess n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnt
        have hnN := Finset.mem_range.mp hn
        have hnlarge : B < n := by
          have : ¬ n ≤ B := by
            intro hle
            apply hnt
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hle⟩
          omega
        exact hzero n hnlarge
      rw [heq]
      have ht_sub : t ⊆ Finset.range (B+1) := by
        intro n hn
        exact Finset.mem_range.mpr (by
          have hmem := Finset.mem_filter.mp hn
          omega)
      exact Finset.sum_le_sum_of_subset_of_nonneg ht_sub
        (fun n hn hnt => fibTripleExcess_nonneg n)
    exact (not_lt_of_ge hle) hN

end MathGacha
