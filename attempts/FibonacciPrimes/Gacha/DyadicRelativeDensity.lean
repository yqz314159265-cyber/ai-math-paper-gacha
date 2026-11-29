import Gacha.DyadicPrimeFraction
import Gacha.PrimeRelativeDensity
import Mathlib.Tactic

open Filter Topology
open scoped Nat.Prime

namespace MathGacha

/-- A pointwise logarithmic threshold retains density one among the primes
inside each dyadic window. -/
theorem pointwiseGoodFibPrimesWindowRelativeDensityOne (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (((pointwiseGoodFibPrimes K (2*N)).filter (fun p => N<p)).card:ℝ) /
        (((Finset.Ioc N (2*N)).filter Nat.Prime).card:ℝ)) atTop (𝓝 1) := by
  let pcount (N : ℕ) : ℝ := (2*N).primeCounting
  let gcount (N : ℕ) : ℝ := (pointwiseGoodFibPrimes K (2*N)).card
  let wcount (N : ℕ) : ℝ := ((Finset.Ioc N (2*N)).filter Nat.Prime).card
  let sgcount (N : ℕ) : ℝ := ((pointwiseGoodFibPrimes K (2*N)).filter (fun p => N<p)).card
  have hmap : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with N hN
    omega
  have hgood : Tendsto (fun N : ℕ => gcount N / pcount N) atTop (𝓝 1) := by
    simpa only [gcount,pcount, Function.comp_def] using (pointwiseFibPrimeRelativeDensityOne K hK).comp hmap
  have hdeficit : Tendsto (fun N : ℕ => 1-gcount N/pcount N) atTop (𝓝 0) := by
    have hh := tendsto_const_nhds (x:=(1:ℝ)).sub hgood
    simpa using hh
  have hscaled : Tendsto (fun N : ℕ => (20/3:ℝ)*(1-gcount N/pcount N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(20/3:ℝ))).mul hdeficit
  have hlower : Tendsto (fun N : ℕ => 1-(20/3:ℝ)*(1-gcount N/pcount N)) atTop (𝓝 1) := by
    have hh := tendsto_const_nhds (x:=(1:ℝ)).sub hscaled
    simpa using hh
  have hwindow : ∀ᶠ N : ℕ in atTop,
      (3/20:ℝ)*pcount N < wcount N := by
    filter_upwards [eventually_dyadicPrimeFraction] with N hN
    simpa [pcount,wcount] using hN
  have hlarge : ∀ᶠ N : ℕ in atTop, 6≤2*N := by
    filter_upwards [Filter.eventually_ge_atTop (3:ℕ)] with N hN
    omega
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [hwindow,hlarge] with N hfrac hN
    let P := (Finset.range (2*N+1)).filter Nat.Prime
    let G := pointwiseGoodFibPrimes K (2*N)
    let W := (Finset.Ioc N (2*N)).filter Nat.Prime
    let S := G.filter (fun p => N<p)
    have hPcard : P.card=(2*N).primeCounting :=
      (Nat.count_eq_card_filter_range (p:=Nat.Prime) (2*N+1)).symm
    have hGsub : G ⊆ P := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hm,hprime,_⟩
      have hpbound := Finset.mem_range.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpbound,hprime⟩
    have hWsub : W ⊆ P := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI,hprime⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have hpIoc := Finset.mem_Ioc.mp hpI
        omega),hprime⟩
    have hcover : W ⊆ S ∪ (P \ G) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI,hprime⟩
      by_cases hg : p∈G
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hg,(Finset.mem_Ioc.mp hpI).1⟩
      · apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr ⟨hWsub hp,hg⟩
    have hdecomp : (P \ G).card + G.card=P.card := by
      have hh := Finset.card_sdiff_add_card_inter P G
      have hint : P ∩ G=G := Finset.inter_eq_right.mpr hGsub
      rw [hint] at hh
      omega
    have hcards : W.card+G.card ≤ S.card+P.card := by
      have hcovercard := (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
      omega
    have hcast : wcount N+gcount N ≤ sgcount N+pcount N := by
      dsimp [wcount,gcount,sgcount,pcount,W,G,S]
      rw [hPcard] at hcards
      exact_mod_cast hcards
    have hpcount : 0<pcount N := by
      have hh := primeCountingLowerSix (X:=2*N) hN
      have hterm : 0 < (Real.log 2/2)*((2*N:ℕ):ℝ)/Real.log ((2*N:ℕ):ℝ) := by
        have hc : 0<Real.log 2/2 := div_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) (by norm_num)
        exact div_pos (mul_pos hc (by positivity))
          (Real.log_pos (by exact_mod_cast (show 1<2*N by omega)))
      exact lt_of_lt_of_le hterm (by simpa [pcount] using hh)
    have hwcount : 0<wcount N := by
      have hle : (3/20:ℝ)*pcount N < wcount N := by simpa [pcount,wcount] using hfrac
      have hnonneg : 0≤pcount N := Nat.cast_nonneg _
      exact lt_of_le_of_lt (mul_nonneg (by norm_num) hnonneg) hle
    have hgoodle : gcount N ≤ pcount N := by
      dsimp [gcount,pcount]
      exact_mod_cast pointwiseGoodAtMostAll K (2*N)
    have hfrac' : pcount N / wcount N ≤ 20/3 := by
      rw [div_le_iff₀ hwcount]
      nlinarith [hfrac]
    have hnonneg : 0≤1-gcount N/pcount N := by
      rw [sub_nonneg,div_le_one hpcount]
      exact hgoodle
    have hdef : 1-sgcount N/wcount N ≤ (pcount N-gcount N)/wcount N := by
      have hcross : wcount N-sgcount N ≤ pcount N-gcount N := by nlinarith [hcast]
      have hleft : 1-sgcount N/wcount N=(wcount N-sgcount N)/wcount N := by
        field_simp [hwcount.ne']
      rw [hleft]
      exact div_le_div_of_nonneg_right hcross hwcount.le
    have hscale : (pcount N-gcount N)/wcount N ≤ (20/3:ℝ)*(1-gcount N/pcount N) := by
      calc
        (pcount N-gcount N)/wcount N = (1-gcount N/pcount N)*(pcount N/wcount N) := by
          field_simp [hpcount.ne',hwcount.ne']
        _ ≤ (1-gcount N/pcount N)*(20/3) := mul_le_mul_of_nonneg_left hfrac' hnonneg
        _ = (20/3:ℝ)*(1-gcount N/pcount N) := by ring
    have hratio : 1-sgcount N/wcount N ≤ (20/3:ℝ)*(1-gcount N/pcount N) :=
      hdef.trans hscale
    change 1-(20/3:ℝ)*(1-gcount N/pcount N) ≤ sgcount N/wcount N
    linarith
  · filter_upwards [hlarge] with N _
    let G := pointwiseGoodFibPrimes K (2*N)
    let W := (Finset.Ioc N (2*N)).filter Nat.Prime
    let S := G.filter (fun p => N<p)
    have hsub : S ⊆ W := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpG,hpN⟩
      rcases Finset.mem_filter.mp hpG with ⟨hm,hprime,_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpN,Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩,hprime⟩
    have hle : S.card≤W.card := Finset.card_le_card hsub
    exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

end MathGacha
