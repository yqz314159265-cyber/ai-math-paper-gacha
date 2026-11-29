import Gacha.DyadicPrimeLog
import Gacha.DyadicLogError
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open Filter
open Topology

namespace MathGacha

/-- A fixed positive proportion of the primes up to `2n` lie in the dyadic
interval `(n, 2n]`, eventually. -/
theorem eventually_dyadicPrimeFraction :
    ∀ᶠ n : ℕ in Filter.atTop,
      (3 / 20 : ℝ) * ((2 * n).primeCounting : ℝ) <
        (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hε : 0 < (Real.log 4) / 100 := by positivity
  have hchebReal := Chebyshev.eventually_primeCounting_le hε
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1 hchebReal
  have hcheb : ∀ᶠ n : ℕ in atTop,
      ((2 * n).primeCounting : ℝ) ≤
        ((Real.log 4 + Real.log 4 / 100) * (2 * (n : ℝ))) /
          Real.log (2 * (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈A⌉₊] with n hn
    have hge : A ≤ ((2*n:ℕ):ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast (show ⌈A⌉₊≤2*n by omega))
    have hu := hA _ hge
    rw [Nat.floor_natCast] at hu
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hu
  have herror := eventually_dyadicLogError
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ n := by
    exact Filter.eventually_atTop.2 ⟨4, fun _ hn => hn⟩
  filter_upwards [herror, hcheb, hlarge] with n herr hπ hn
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (2 * (n : ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1<2*n by omega)
  have hfinite := dyadicPrimeLogFinite hn
  let c : ℝ := (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ)
  have hfinite' :
      (Real.log 4 / 3) * (n : ℝ) <
        Real.log (n : ℝ) + Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) +
          c * Real.log (2 * (n : ℝ)) := by
    simpa [c] using hfinite
  have hlow : ((97 / 300 : ℝ) * Real.log 4) * (n : ℝ) <
      c * Real.log (2 * (n : ℝ)) := by
    nlinarith [hfinite', herr]
  have hπmul : ((2 * n).primeCounting : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (Real.log 4 + Real.log 4 / 100) * (2 * (n : ℝ)) := by
    calc
      _ ≤ (((Real.log 4 + Real.log 4 / 100) * (2 * (n : ℝ))) /
          Real.log (2 * (n : ℝ))) * Real.log (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hπ (le_of_lt hlog)
      _ = (Real.log 4 + Real.log 4 / 100) * (2 * (n : ℝ)) := by
            exact div_mul_cancel₀ _ hlog.ne'
  have hscaled : (3 / 20 : ℝ) * ((2 * n).primeCounting : ℝ) *
      Real.log (2 * (n : ℝ)) ≤ ((303 / 1000 : ℝ) * Real.log 4) * (n : ℝ) := by
    nlinarith [hπmul]
  have hcoeff : ((303 / 1000 : ℝ) * Real.log 4) * (n : ℝ) <
      ((97 / 300 : ℝ) * Real.log 4) * (n : ℝ) := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith only [mul_pos hlog4 hn0]
  have hmul : (3 / 20 : ℝ) * ((2 * n).primeCounting : ℝ) *
      Real.log (2 * (n : ℝ)) < c * Real.log (2 * (n : ℝ)) :=
    lt_of_le_of_lt hscaled (lt_trans hcoeff hlow)
  have hresult := lt_of_mul_lt_mul_right hmul hlog.le
  simpa [c] using hresult

end MathGacha
