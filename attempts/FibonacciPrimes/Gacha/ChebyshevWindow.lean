import Gacha.PairCountWitness
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open scoped Nat.Prime
namespace MathGacha

theorem primeCounting_window_128 {N : ℕ} (hN : 128 ≤ N) :
    2 * N.primeCounting ≤ (128*N).primeCounting := by
  have hY6 : 6 ≤ 128*N := by omega
  have hNreal : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hYreal : 1 < ((128*N:ℕ):ℝ) := by exact_mod_cast (show 1<128*N by omega)
  have hupper : (N.primeCounting:ℝ) ≤ Real.log 4*(N:ℝ)/Real.log (Real.sqrt N)+Real.sqrt N := by
    simpa using Chebyshev.pi_le_log4_mul_div hNreal
  have hcheb := primeCountingLowerSix (X:=128*N) hY6
  have hlogN : 0 < Real.log (N:ℝ) := Real.log_pos hNreal
  have hsqrt : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlogSqrt : Real.log (Real.sqrt (N:ℝ)) = Real.log (N:ℝ)/2 := by
    rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ N)]
  have hlog128 : Real.log 128 ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogbound : Real.log (128*(N:ℝ)) ≤ 2*Real.log (N:ℝ) := by
    rw [Real.log_mul (by norm_num : (128:ℝ) ≠ 0) (by positivity : (N:ℝ) ≠ 0)]
    linarith
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogYpos : 0 < Real.log (128*(N:ℝ)) := Real.log_pos (by exact_mod_cast (show 1<128*N by omega))
  have hcheb' : (Real.log 2/2)*(128*(N:ℝ))/Real.log (128*(N:ℝ)) ≤
      ((128*N).primeCounting:ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcheb
  have hbase : 16*(N:ℝ)*Real.log (128*(N:ℝ)) ≤
      (Real.log 2/2)*(128*(N:ℝ))*Real.log (N:ℝ) := by
    calc
      16*(N:ℝ)*Real.log (128*(N:ℝ)) ≤ 32*(N:ℝ)*Real.log (N:ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlogbound (show 0≤16*(N:ℝ) by positivity)
        nlinarith
      _ ≤ 64*Real.log 2*(N:ℝ)*Real.log (N:ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hlog2 (show 0≤32*(N:ℝ)*Real.log (N:ℝ) by positivity)
        nlinarith
      _ = (Real.log 2/2)*(128*(N:ℝ))*Real.log (N:ℝ) := by ring
  have hlower : 16*(N:ℝ)/Real.log (N:ℝ) ≤ ((128*N).primeCounting:ℝ) := by
    have hfrac : 16*(N:ℝ)/Real.log (N:ℝ) ≤ (Real.log 2/2)*(128*(N:ℝ))/Real.log (128*(N:ℝ)) := (div_le_div_iff₀ hlogN hlogYpos).2 hbase
    exact hfrac.trans hcheb'
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2up := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    calc
      Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num
      _ ≤ 2 := by nlinarith
  have hlogNle : Real.log (N:ℝ) ≤ 2*Real.sqrt (N:ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hsqrt
    rw [hlogSqrt] at hh
    nlinarith
  have hsqrtBound : Real.sqrt (N:ℝ) ≤ 4*(N:ℝ)/Real.log (N:ℝ) := by
    rw [le_div_iff₀ hlogN]
    have hsquare : Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ)=(N:ℝ) := Real.mul_self_sqrt (by positivity)
    have hm := mul_le_mul_of_nonneg_left hlogNle hsqrt.le
    nlinarith
  have hprod : Real.log 4*(N:ℝ)/(Real.log (N:ℝ)/2) ≤ 4*(N:ℝ)/Real.log (N:ℝ) := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ)<Real.log (N:ℝ)/2) hlogN]
    have hm := mul_le_mul_of_nonneg_right hlog4 (show 0≤(N:ℝ)*Real.log (N:ℝ) by positivity)
    nlinarith
  have hupper' : (N.primeCounting:ℝ) ≤ 8*(N:ℝ)/Real.log (N:ℝ) := by
    have hh := hupper
    rw [hlogSqrt] at hh
    calc
      (N.primeCounting:ℝ) ≤ Real.log 4*(N:ℝ)/(Real.log (N:ℝ)/2)+Real.sqrt (N:ℝ) := hh
      _ ≤ 4*(N:ℝ)/Real.log (N:ℝ)+4*(N:ℝ)/Real.log (N:ℝ) := add_le_add hprod hsqrtBound
      _ = 8*(N:ℝ)/Real.log (N:ℝ) := by ring
  have hreal : 2*(N.primeCounting:ℝ) ≤ ((128*N).primeCounting:ℝ) := by
    calc
      2*(N.primeCounting:ℝ) ≤ 2*(8*(N:ℝ)/Real.log (N:ℝ)) := by exact mul_le_mul_of_nonneg_left hupper' (by norm_num : (0:ℝ) ≤ 2)
      _ = 16*(N:ℝ)/Real.log (N:ℝ) := by ring
      _ ≤ ((128*N).primeCounting:ℝ) := hlower
  exact_mod_cast hreal

end MathGacha
