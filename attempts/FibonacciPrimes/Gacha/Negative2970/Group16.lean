import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2953 : ¬ (Nat.fib 2953).Prime :=
  fibCompositeOfFastFibDivisor (n:=2953) (d:=112213) (by decide +kernel)

theorem noFibPrimeAt2957 : ¬ (Nat.fib 2957).Prime :=
  fibCompositeOfFastFibDivisor (n:=2957) (d:=3791004109) (by decide +kernel)

theorem noFibPrimeAt2963 : ¬ (Nat.fib 2963).Prime :=
  fibCompositeOfFastFibDivisor (n:=2963) (d:=101767603978409) (by decide +kernel)

theorem noFibPrimeAt2969 : ¬ (Nat.fib 2969).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2969) 2969 (Nat.fastFib 2969) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2969 hcheck (by rwa [Nat.fastFib_eq])

def primeIndexRange16 : List ℕ := [2953, 2957, 2963, 2969]

/-- All Fibonacci values in the interval 2953..2970 are composite. -/
theorem noFibPrimeRangeGroup16 {n : ℕ} (hnlo : 2953 ≤ n) (hnhi : n ≤ 2970) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange16 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange16]
  simp only [primeIndexRange16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2953 hp
  · exact noFibPrimeAt2957 hp
  · exact noFibPrimeAt2963 hp
  · exact noFibPrimeAt2969 hp

end MathGacha
