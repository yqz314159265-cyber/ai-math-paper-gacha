import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology

namespace MathGacha

/-- The logarithmic losses from the small binomial factors are sublinear. -/
theorem eventually_dyadicLogError :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) + Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ))
      ≤ (Real.log 4/100)*(n:ℝ) := by
  have hlin : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsqrt : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero
  have hdouble : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) tendsto_id
  have hsecond : Tendsto (fun x : ℝ => Real.sqrt (2*x)*Real.log (2*x)/x) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun x : ℝ => Real.log (2*x)/Real.sqrt (2*x)*2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,zero_mul] using
        (hsqrt.comp hdouble).mul (tendsto_const_nhds (x:=(2:ℝ)))
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hx2 : 0<2*x := by positivity
    have hr : Real.sqrt (2*x) / x = 2 / Real.sqrt (2*x) :=
      (div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx2).ne').mpr (Real.mul_self_sqrt hx2.le)
    calc
      _ = (2 / Real.sqrt (2*x)) * Real.log (2*x) := by ring
      _ = _ := by rw [← hr]; ring
  have hall : Tendsto (fun x : ℝ => Real.log x / x + Real.sqrt (2*x)*Real.log (2*x)/x)
      atTop (𝓝 0) := by simpa only [add_zero] using hlin.add hsecond
  have hnat := hall.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall := hnat.eventually_lt_const (show 0 < Real.log 4/100 by positivity)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with n he hn
  change Real.log (n:ℝ)/(n:ℝ) + Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ))/(n:ℝ) < _ at he
  rw [← add_div] at he
  exact ((div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp he).le

end MathGacha
