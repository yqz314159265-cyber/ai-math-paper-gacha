import Gacha.DyadicBinomialPrimes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Nat

namespace MathGacha

/-- The dyadic binomial estimate forces a logarithmic contribution from the
primes in `(n, 2n]`. -/
theorem dyadicPrimeLogFinite {n : ℕ} (hn : 4 ≤ n) :
    (Real.log 4/3)*(n:ℝ) < Real.log (n:ℝ) +
      Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) +
      (((Finset.Ioc n (2*n)).filter Nat.Prime).card:ℝ)*Real.log (2*(n:ℝ)) := by
  let Q := ((Finset.Ioc n (2*n)).filter Nat.Prime).card
  let s := Nat.sqrt (2*n)
  let m := 2*n/3
  have hn2 : 2 < n := by omega
  have hnpos : 0 < (n:ℝ) := by positivity
  have h2npos : 0 < (2*(n:ℝ)) := by positivity
  have hcentral : (4:ℝ)^n < (n:ℝ)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom n hn
  have hlogMain := Real.log_lt_log (by positivity : (0:ℝ)<(4:ℝ)^n) hcentral
  rw [Real.log_pow, Real.log_mul (by positivity : (n:ℝ) ≠ 0)
    (by exact_mod_cast (Nat.centralBinom_pos n).ne')] at hlogMain
  have hcentralBound : Nat.centralBinom n ≤
      (2*n)^s * 4^m * (2*n)^Q := by
    exact centralBinom_le_dyadicPrimeProduct hn2
  have hcentralReal : (n.centralBinom:ℝ) ≤ (2*(n:ℝ))^s * (4:ℝ)^m * (2*(n:ℝ))^Q := by
    exact_mod_cast hcentralBound
  have hcentralLog := Real.log_le_log (show (0:ℝ)<n.centralBinom by exact_mod_cast Nat.centralBinom_pos n) hcentralReal
  rw [Real.log_mul (by positivity : (2*(n:ℝ))^s*(4:ℝ)^m ≠ 0)
      (by positivity : (2*(n:ℝ))^Q ≠ 0),
    Real.log_mul (by positivity : (2*(n:ℝ))^s ≠ 0) (by positivity : (4:ℝ)^m ≠ 0),
    Real.log_pow, Real.log_pow, Real.log_pow] at hcentralLog
  have hsqrt : (s:ℝ) ≤ Real.sqrt (2*(n:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Real.nat_sqrt_le_real_sqrt (a:=2*n))
  have hdivNat : m*3 ≤ 2*n := Nat.div_mul_le_self _ _
  have hdiv : (m:ℝ) ≤ (2*(n:ℝ))/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).2
    exact_mod_cast hdivNat
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogTerm : (m:ℝ)*Real.log 4 ≤ ((2*(n:ℝ))/3)*Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv hlog4.le
  have hlogCB : Real.log (Nat.centralBinom n:ℝ) ≤
      (s:ℝ)*Real.log (2*(n:ℝ)) + (m:ℝ)*Real.log 4 +
        (Q:ℝ)*Real.log (2*(n:ℝ)) := by
    exact hcentralLog
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hlog2n : 0 < Real.log (2*(n:ℝ)) := Real.log_pos (by linarith)
  have hsqrtTerm : (s:ℝ)*Real.log (2*(n:ℝ)) ≤
      Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) :=
    mul_le_mul_of_nonneg_right hsqrt hlog2n.le
  have hmain : (n:ℝ)*Real.log 4 < Real.log (n:ℝ) +
      Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) +
      (Q:ℝ)*Real.log (2*(n:ℝ)) + ((2*(n:ℝ))/3)*Real.log 4 := by
    calc
      (n:ℝ)*Real.log 4 < Real.log (n:ℝ)+Real.log (Nat.centralBinom n:ℝ) := hlogMain
      _ ≤ Real.log (n:ℝ) + ((s:ℝ)*Real.log (2*(n:ℝ)) + (m:ℝ)*Real.log 4 +
          (Q:ℝ)*Real.log (2*(n:ℝ))) := by linarith only [hlogCB]
      _ ≤ Real.log (n:ℝ) + Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) +
          (Q:ℝ)*Real.log (2*(n:ℝ)) + ((2*(n:ℝ))/3)*Real.log 4 := by
        nlinarith [hsqrtTerm,hlogTerm]
  have hfinal : (n:ℝ)*Real.log 4 - ((2*(n:ℝ))/3)*Real.log 4 <
      Real.log (n:ℝ) + Real.sqrt (2*(n:ℝ))*Real.log (2*(n:ℝ)) +
        (Q:ℝ)*Real.log (2*(n:ℝ)) := by linarith
  have hcoef : (n:ℝ)*Real.log 4 - ((2*(n:ℝ))/3)*Real.log 4 =
      (Real.log 4/3)*(n:ℝ) := by ring
  rw [hcoef] at hfinal
  simpa [Q] using hfinal

end MathGacha
