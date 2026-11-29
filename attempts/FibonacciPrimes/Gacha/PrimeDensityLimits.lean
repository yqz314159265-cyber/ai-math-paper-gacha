import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

namespace MathGacha

open Filter
open Topology

noncomputable def primeDensityEnvelope (K : ℕ → ℕ) (C D : ℝ) (n : ℕ) : ℝ :=
  C * (K n : ℝ) / Real.log (n : ℝ) +
    D * ((K n : ℝ) + 1) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)

theorem primeDensity_log_inverse_tendsto_zero :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp hlog

theorem primeDensity_log_sq_sqrt_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hLittle : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[atTop] fun x => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 2 : ℝ))
  have hReal : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hLittle.tendsto_div_nhds_zero
  have hNat := hReal.comp tendsto_natCast_atTop_atTop
  convert hNat using 1
  ext n
  simp [Real.sqrt_eq_rpow]

/-- The remainder vanishes for every cutoff whose size is at most logarithmic
in the limit; the only cutoff hypothesis is convergence of `K/log`. -/
theorem primeDensity_remainder_tendsto_zero
    (K : ℕ → ℕ) (D c : ℝ)
    (hRatio : Tendsto (fun n : ℕ => (K n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
      D * ((K n : ℝ) + 1) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hInv := primeDensity_log_inverse_tendsto_zero
  have hSum : Tendsto
      (fun n : ℕ => (K n : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹)
      atTop (𝓝 c) := by simpa using hRatio.add hInv
  have hLogSq := primeDensity_log_sq_sqrt_tendsto_zero
  have hFact : Tendsto (fun n : ℕ =>
      ((K n : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹) *
        (Real.log (n : ℝ) ^ 2 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa using hSum.mul hLogSq
  have hScaled := hFact.const_mul D
  have hScaled0 : Tendsto (fun n : ℕ =>
      D * ((K n : ℝ) / Real.log (n : ℝ) + (Real.log (n : ℝ))⁻¹) *
        (Real.log (n : ℝ) ^ 2 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_assoc] using hScaled
  refine Tendsto.congr' ?_ hScaled0
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hnreal)
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  field_simp [hlog, hsqrt]

/-- General finite logarithmic coefficient: the full envelope converges to
`C*c`, with no sign restriction on `C`, `D`, or `c`. -/
theorem primeDensityEnvelope_tendsto
    (K : ℕ → ℕ) (C D c : ℝ)
    (hRatio : Tendsto (fun n : ℕ => (K n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => primeDensityEnvelope K C D n) atTop (𝓝 (C * c)) := by
  have hFirst : Tendsto (fun n : ℕ => C * ((K n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (C * c)) := hRatio.const_mul C
  have hSecond := primeDensity_remainder_tendsto_zero K D c hRatio
  have h := hFirst.add hSecond
  simpa [primeDensityEnvelope, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

end MathGacha
