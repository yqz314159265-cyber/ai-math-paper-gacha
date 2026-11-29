import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2437 : ¬ (Nat.fib 2437).Prime :=
  fibCompositeOfFastFibDivisor (n:=2437) (d:=20099504085842506688472040548209) (by decide +kernel)

theorem noFibPrimeAt2441 : ¬ (Nat.fib 2441).Prime :=
  fibCompositeOfFastFibDivisor (n:=2441) (d:=18562042252652787841) (by decide +kernel)

theorem noFibPrimeAt2447 : ¬ (Nat.fib 2447).Prime :=
  fibCompositeOfFastFibDivisor (n:=2447) (d:=518856799773908413) (by decide +kernel)

theorem noFibPrimeAt2459 : ¬ (Nat.fib 2459).Prime :=
  fibCompositeOfFastFibDivisor (n:=2459) (d:=1588513) (by decide +kernel)

theorem noFibPrimeAt2467 : ¬ (Nat.fib 2467).Prime :=
  fibCompositeOfFastFibDivisor (n:=2467) (d:=4933) (by decide +kernel)

theorem noFibPrimeAt2473 : ¬ (Nat.fib 2473).Prime :=
  fibCompositeOfFastFibDivisor (n:=2473) (d:=4451401) (by decide +kernel)

theorem noFibPrimeAt2477 : ¬ (Nat.fib 2477).Prime :=
  fibCompositeOfFastFibDivisor (n:=2477) (d:=653929) (by decide +kernel)

theorem noFibPrimeAt2503 : ¬ (Nat.fib 2503).Prime :=
  fibCompositeOfFastFibDivisor (n:=2503) (d:=15017) (by decide +kernel)

theorem noFibPrimeAt2521 : ¬ (Nat.fib 2521).Prime :=
  fibCompositeOfFastFibDivisor (n:=2521) (d:=188748495207800592509845140106662160297) (by decide +kernel)

theorem noFibPrimeAt2531 : ¬ (Nat.fib 2531).Prime :=
  fibCompositeOfFastFibDivisor (n:=2531) (d:=20249) (by decide +kernel)

theorem noFibPrimeAt2539 : ¬ (Nat.fib 2539).Prime :=
  fibCompositeOfFastFibDivisor (n:=2539) (d:=5077) (by decide +kernel)

theorem noFibPrimeAt2543 : ¬ (Nat.fib 2543).Prime :=
  fibCompositeOfFastFibDivisor (n:=2543) (d:=296003490885035937887642897113138704541280842229) (by decide +kernel)

theorem noFibPrimeAt2549 : ¬ (Nat.fib 2549).Prime :=
  fibCompositeOfFastFibDivisor (n:=2549) (d:=14858874127827575003296838211568411786813) (by decide +kernel)

theorem noFibPrimeAt2551 : ¬ (Nat.fib 2551).Prime :=
  fibCompositeOfFastFibDivisor (n:=2551) (d:=198977) (by decide +kernel)

theorem noFibPrimeAt2557 : ¬ (Nat.fib 2557).Prime :=
  fibCompositeOfFastFibDivisor (n:=2557) (d:=5113) (by decide +kernel)

theorem noFibPrimeAt2579 : ¬ (Nat.fib 2579).Prime :=
  fibCompositeOfFastFibDivisor (n:=2579) (d:=2119937) (by decide +kernel)

def primeIndexRange12 : List ℕ := [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579]

/-- All Fibonacci values in the interval 2437..2590 are composite. -/
theorem noFibPrimeRangeGroup12 {n : ℕ} (hnlo : 2437 ≤ n) (hnhi : n ≤ 2590) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange12 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange12]
  simp only [primeIndexRange12, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2437 hp
  · exact noFibPrimeAt2441 hp
  · exact noFibPrimeAt2447 hp
  · exact noFibPrimeAt2459 hp
  · exact noFibPrimeAt2467 hp
  · exact noFibPrimeAt2473 hp
  · exact noFibPrimeAt2477 hp
  · exact noFibPrimeAt2503 hp
  · exact noFibPrimeAt2521 hp
  · exact noFibPrimeAt2531 hp
  · exact noFibPrimeAt2539 hp
  · exact noFibPrimeAt2543 hp
  · exact noFibPrimeAt2549 hp
  · exact noFibPrimeAt2551 hp
  · exact noFibPrimeAt2557 hp
  · exact noFibPrimeAt2579 hp

end MathGacha
