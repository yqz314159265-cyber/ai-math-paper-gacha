import Gacha.FibonacciCubeThue
import Gacha.ThueBoundedNorm
import Gacha.ModularCubes
import Mathlib.Tactic

open ArithmeticFunction

namespace MathGacha

/-- A cube Fibonacci value at an odd index through 14000 is the trivial one.

The Thue reduction supplies both the cubic equation and its square-norm
condition. The latter is used explicitly to bound the second coordinate. -/
theorem boundedOddFibCube {n z : ℕ} (hnOdd : Odd n) (hn : n ≤ 14000)
    (hFib : Nat.fib n = z ^ 3) : z = 1 := by
  obtain ⟨k, hk⟩ := hnOdd
  have hOddCube : ∃ k : ℕ, Nat.fib (2 * k + 1) = z ^ 3 := by
    exact ⟨k, by rwa [hk] at hFib⟩
  obtain ⟨a, b, hThue, hSquareNorm⟩ :=
    (fibonacciOddCubeIffThueNorm z).mp hOddCube
  have hFibBound : Nat.fib n ≤ (10 ^ 1000) ^ 3 := by
    calc
      Nat.fib n ≤ Nat.fib 14000 := Nat.fib_mono hn
      _ = Nat.fastFib 14000 := by rw [← Nat.fastFib_eq]
      _ ≤ (10 ^ 1000) ^ 3 := by decide +kernel
  have hzBound : z ≤ 10 ^ 1000 := by
    by_contra h
    have hlt : 10 ^ 1000 < z := Nat.lt_of_not_ge h
    have hpow : (10 ^ 1000) ^ 3 < z ^ 3 :=
      Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
    rw [hFib] at hFibBound
    omega
  have hbInt : |b| ≤ (10 ^ 1000 : ℤ) := by
    have hzNonneg : (0 : ℤ) ≤ (z : ℤ) := Nat.cast_nonneg z
    have hbSmall : |b| ≤ (z : ℤ) := by
      have hAbsSq : (|b| : ℤ) ^ 2 ≤ (z : ℤ) ^ 2 := by
        rw [sq_abs]
        nlinarith [hSquareNorm]
      exact (sq_le_sq₀ (abs_nonneg b) hzNonneg).mp hAbsSq
    have hzBoundInt : (z : ℤ) ≤ (10 ^ 1000 : ℤ) := by
      exact_mod_cast hzBound
    exact hbSmall.trans hzBoundInt
  exact thueBoundedSquareNorm hThue hSquareNorm hbInt

/-- For prime indices in the bounded range, the five-Mangoldt criterion
holds without a residue-class restriction. -/
theorem primeIndexFiveMangoldtUpTo14000 {p : ℕ} (hp : p.Prime)
    (h5 : 5 < p) (hpBound : p ≤ 14000) :
    (Nat.fib p).Prime ↔
      Real.log (Nat.fib p) < 5 * vonMangoldt (Nat.fib p) := by
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hpFibLower : p ≤ Nat.fib p := Nat.le_fib_self (by omega)
  have hNoCube : ¬ ∃ z : ℕ, Nat.fib p = z ^ 3 := by
    rintro ⟨z, hz⟩
    have hzOne := boundedOddFibCube hpOdd hpBound hz
    rw [hzOne] at hz
    simp at hz
    omega
  exact nonsquare_noncube_primeIffFiveMangoldt (by omega)
    (oddIndexFibNotSquare p hpOdd (by omega)) hNoCube

end MathGacha
