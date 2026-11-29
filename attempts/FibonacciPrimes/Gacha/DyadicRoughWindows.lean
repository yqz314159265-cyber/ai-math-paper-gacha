import Gacha.DyadicPrimeFraction
import Gacha.PrimeRelativeDensity

open Filter

namespace MathGacha

/-- Global roughness and a lower count of ordinary primes in the window
give a lower count of rough primes in the same window. -/
theorem dyadicRoughWindowAt {n : ℕ} {c d : ℝ} (hn : 1≤n)
    (hrough : d < ((logarithmicallyRoughFibPrimes c (2*n)).card:ℝ)/(2*n).primeCounting)
    (hwin : (3/20:ℝ)*((2*n).primeCounting:ℝ) <
      (((Finset.Ioc n (2*n)).filter Nat.Prime).card:ℝ)) :
    (d-17/20)*((2*n).primeCounting:ℝ) <
      (((logarithmicallyRoughFibPrimes c (2*n)).filter (fun p => n<p)).card:ℝ) := by
  classical
  let R := logarithmicallyRoughFibPrimes c (2*n)
  let W := (Finset.Ioc n (2*n)).filter Nat.Prime
  let S := (Finset.range (2*n+1)).filter Nat.Prime
  have hc : S.card=(2*n).primeCounting := (Nat.count_eq_card_filter_range (p:=Nat.Prime) _).symm
  have hsub : R ∪ W ⊆ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with hr|hw
    · obtain ⟨hb,hp',_⟩ := Finset.mem_filter.mp (show p ∈
          (Finset.range (2*n+1)).filter (fun p : ℕ => p.Prime ∧
            c*(p:ℝ)*Real.log p < ((Nat.fib p).minFac:ℝ)) from hr)
      exact Finset.mem_filter.mpr ⟨hb,hp'⟩
    · obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hb).2; omega),hp'⟩
  have hinter : R ∩ W ⊆ R.filter (fun p => n<p) := by
    intro p hp
    obtain ⟨hr,hw⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hr,(Finset.mem_Ioc.mp (Finset.mem_filter.mp hw).1).1⟩
  have hcount : R.card + W.card ≤ (2*n).primeCounting + (R.filter (fun p => n<p)).card := by
    have h := Finset.card_union_add_card_inter R W
    have hu := Finset.card_le_card hsub
    have hi := Finset.card_le_card hinter
    omega
  have hreal : (R.card:ℝ) + (W.card:ℝ) ≤ ((2*n).primeCounting:ℝ)+(R.filter (fun p => n<p)).card := by
    exact_mod_cast hcount
  have hposN : 0<(2*n).primeCounting :=
    lt_of_lt_of_le (by decide : 0<Nat.primeCounting 2) (Nat.monotone_primeCounting (by omega))
  have hr : d*((2*n).primeCounting:ℝ) < R.card :=
    (lt_div_iff₀ (by exact_mod_cast hposN : (0:ℝ)<(2*n).primeCounting)).mp hrough
  change (3/20:ℝ)*((2*n).primeCounting:ℝ)<(W.card:ℝ) at hwin
  change (d-17/20)*((2*n).primeCounting:ℝ)<((R.filter (fun p => n<p)).card:ℝ)
  nlinarith only [hr,hwin,hreal]

/-- In every sufficiently large dyadic interval, more than one tenth of
the full prime count up to its endpoint is attained by rough Fibonacci indices. -/
theorem eventually_dyadicRoughFibPrimes :
    ∀ᶠ n : ℕ in atTop, (1/10:ℝ)*((2*n).primeCounting:ℝ) <
      (((logarithmicallyRoughFibPrimes (1/2147483648) (2*n)).filter (fun p => n<p)).card:ℝ) := by
  have hr := logarithmicRoughFraction (1/2147483648) (19/20) (by norm_num)
    (by linarith only [fibonacciSieveExpSix_lt])
  obtain ⟨B,hB⟩ := eventually_atTop.1 hr
  filter_upwards [eventually_dyadicPrimeFraction, eventually_ge_atTop (max B 1)] with n hwin hn
  have h := dyadicRoughWindowAt (by omega : 1≤n) (hB (2*n) (by omega)) hwin
  simpa only [show (19/20:ℝ)-17/20=1/10 by norm_num] using h

/-- At the original 90-percent prefix threshold the same dyadic interval
retains more than one twentieth of the full prime count at its endpoint. -/
theorem eventually_dyadicRoughAtOriginalThreshold :
    ∀ᶠ n : ℕ in atTop, (1/20:ℝ)*((2*n).primeCounting:ℝ) <
      (((logarithmicallyRoughFibPrimes (1/1073741824) (2*n)).filter (fun p => n<p)).card:ℝ) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 nineTenthsLogRoughFibPrimes
  filter_upwards [eventually_dyadicPrimeFraction, eventually_ge_atTop (max B 1)] with n hwin hn
  have h := dyadicRoughWindowAt (by omega : 1≤n) (hB (2*n) (by omega)) hwin
  simpa only [show (9/10:ℝ)-17/20=1/20 by norm_num] using h

end MathGacha
