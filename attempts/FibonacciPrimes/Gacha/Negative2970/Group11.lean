import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2333 : ¬ (Nat.fib 2333).Prime :=
  fibCompositeOfFastFibDivisor (n:=2333) (d:=81575677) (by decide +kernel)

theorem noFibPrimeAt2339 : ¬ (Nat.fib 2339).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2339) 2339 (Nat.fastFib 2339) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2339 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2341 : ¬ (Nat.fib 2341).Prime :=
  fibCompositeOfFastFibDivisor (n:=2341) (d:=4934205293) (by decide +kernel)

theorem noFibPrimeAt2347 : ¬ (Nat.fib 2347).Prime :=
  fibCompositeOfFastFibDivisor (n:=2347) (d:=2524164812058553) (by decide +kernel)

theorem noFibPrimeAt2351 : ¬ (Nat.fib 2351).Prime :=
  fibCompositeOfFastFibDivisor (n:=2351) (d:=1551661) (by decide +kernel)

theorem noFibPrimeAt2357 : ¬ (Nat.fib 2357).Prime :=
  fibCompositeOfFastFibDivisor (n:=2357) (d:=4202691924603973) (by decide +kernel)

theorem noFibPrimeAt2371 : ¬ (Nat.fib 2371).Prime :=
  fibCompositeOfFastFibDivisor (n:=2371) (d:=252508403473) (by decide +kernel)

theorem noFibPrimeAt2377 : ¬ (Nat.fib 2377).Prime :=
  fibCompositeOfFastFibDivisor (n:=2377) (d:=2457817) (by decide +kernel)

theorem noFibPrimeAt2381 : ¬ (Nat.fib 2381).Prime :=
  fibCompositeOfFastFibDivisor (n:=2381) (d:=80953) (by decide +kernel)

theorem noFibPrimeAt2383 : ¬ (Nat.fib 2383).Prime :=
  fibCompositeOfFastFibDivisor (n:=2383) (d:=7462906334138869) (by decide +kernel)

theorem noFibPrimeAt2389 : ¬ (Nat.fib 2389).Prime :=
  fibCompositeOfFastFibDivisor (n:=2389) (d:=128461119916890112649244158680321) (by decide +kernel)

theorem noFibPrimeAt2393 : ¬ (Nat.fib 2393).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2393) 2393 (Nat.fastFib 2393) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2393 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2399 : ¬ (Nat.fib 2399).Prime :=
  fibCompositeOfFastFibDivisor (n:=2399) (d:=58108577) (by decide +kernel)

theorem noFibPrimeAt2411 : ¬ (Nat.fib 2411).Prime :=
  fibCompositeOfFastFibDivisor (n:=2411) (d:=81973) (by decide +kernel)

theorem noFibPrimeAt2417 : ¬ (Nat.fib 2417).Prime :=
  fibCompositeOfFastFibDivisor (n:=2417) (d:=476037817) (by decide +kernel)

theorem noFibPrimeAt2423 : ¬ (Nat.fib 2423).Prime :=
  fibCompositeOfFastFibDivisor (n:=2423) (d:=14537) (by decide +kernel)

def primeIndexRange11 : List ℕ := [2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]

/-- All Fibonacci values in the interval 2333..2436 are composite. -/
theorem noFibPrimeRangeGroup11 {n : ℕ} (hnlo : 2333 ≤ n) (hnhi : n ≤ 2436) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange11 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange11]
  simp only [primeIndexRange11, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2333 hp
  · exact noFibPrimeAt2339 hp
  · exact noFibPrimeAt2341 hp
  · exact noFibPrimeAt2347 hp
  · exact noFibPrimeAt2351 hp
  · exact noFibPrimeAt2357 hp
  · exact noFibPrimeAt2371 hp
  · exact noFibPrimeAt2377 hp
  · exact noFibPrimeAt2381 hp
  · exact noFibPrimeAt2383 hp
  · exact noFibPrimeAt2389 hp
  · exact noFibPrimeAt2393 hp
  · exact noFibPrimeAt2399 hp
  · exact noFibPrimeAt2411 hp
  · exact noFibPrimeAt2417 hp
  · exact noFibPrimeAt2423 hp

end MathGacha
