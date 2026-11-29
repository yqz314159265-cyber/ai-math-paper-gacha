import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

namespace MathGacha

open Filter Topology

/-- The running maximum of a natural-valued sequence. -/
def runningMax (K : ℕ → ℕ) (X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).sup K)

theorem runningMax_mono (K : ℕ → ℕ) : Monotone (runningMax K) := by
  intro X Y hXY
  apply Finset.sup_le
  intro n hn
  apply Finset.le_sup
  exact Finset.mem_range.mpr (by
    have hn' : n < X + 1 := Finset.mem_range.mp hn
    omega)

theorem le_runningMax (K : ℕ → ℕ) {n X : ℕ} (hn : n ≤ X) :
    K n ≤ runningMax K X := by
  apply Finset.le_sup
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)

/-- The running maximum of a sublogarithmic sequence is sublogarithmic. -/
theorem runningMax_div_log_tendsto_zero (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ => (K n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (runningMax K X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.1 (hK.eventually (eventually_lt_nhds hδ)))
  let N : ℕ := max N₀ 2
  have htail (n : ℕ) (hn : N ≤ n) :
      (K n : ℝ) / Real.log (n : ℝ) < δ := by
    apply hN₀ n
    exact le_trans (le_max_left _ _) hn
  have hlogpos (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hn
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hprefix : Tendsto (fun X : ℕ => (runningMax K N : ℝ) * (Real.log (X : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using hinv.const_mul (runningMax K N : ℝ)
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.1 hprefix) δ hδ
  refine ⟨max X₀ (N+2), ?_⟩
  intro X hX
  have hXN : N ≤ X := by
    have : N + 2 ≤ X := le_trans (Nat.le_max_right X₀ (N + 2)) hX
    omega
  have hXlog : 0 < Real.log (X : ℝ) := hlogpos X (by omega)
  have hmax : (runningMax K X : ℝ) ≤ max (runningMax K N : ℝ) (δ * Real.log (X : ℝ)) := by
    obtain ⟨p, hp, hpEq⟩ := Finset.exists_mem_eq_sup (s := Finset.range (X + 1)) (by simp) K
    have hpX : p ≤ X := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    dsimp [runningMax]
    rw [hpEq]
    by_cases hpN : p < N
    · exact le_max_of_le_left (by exact_mod_cast (le_runningMax K (Nat.le_of_lt hpN)))
    · have hNp : N ≤ p := by omega
      have htailp := htail p hNp
      have hplog : 0 < Real.log (p : ℝ) := hlogpos p (by omega)
      have hKp : (K p : ℝ) < δ * Real.log (p : ℝ) := (div_lt_iff₀ hplog).1 htailp
      have hlogmono : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpX)
      have hmul := mul_le_mul_of_nonneg_left hlogmono (le_of_lt hδ)
      exact le_max_of_le_right (le_trans (le_of_lt hKp) hmul)
  have hbound : (runningMax K X : ℝ) / Real.log (X : ℝ) < ε := by
    have hprefixX : (runningMax K N : ℝ) * (Real.log (X : ℝ))⁻¹ < δ := by
      have hx0 := hX₀ X (le_trans (Nat.le_max_left X₀ (N + 2)) hX)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (le_of_lt hXlog)))] at hx0
      simpa [abs_of_pos hXlog] using hx0
    have hprefixmul : (runningMax K N : ℝ) < δ * Real.log (X : ℝ) := by
      apply (div_lt_iff₀ hXlog).1
      simpa [div_eq_mul_inv] using hprefixX
    have htailmul : δ * Real.log (X : ℝ) < ε * Real.log (X : ℝ) :=
      mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hXlog
    have hmx : max (runningMax K N : ℝ) (δ * Real.log (X : ℝ)) < ε * Real.log (X : ℝ) :=
      max_lt_iff.mpr ⟨lt_trans hprefixmul htailmul, htailmul⟩
    apply (div_lt_iff₀ hXlog).2
    exact lt_of_le_of_lt hmax hmx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hXlog))]
  simpa [δ] using hbound

end MathGacha
