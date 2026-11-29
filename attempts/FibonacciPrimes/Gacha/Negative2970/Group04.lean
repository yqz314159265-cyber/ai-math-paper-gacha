import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1471 : ¬ (Nat.fib 1471).Prime :=
  fibCompositeOfFastFibDivisor (n:=1471) (d:=20593) (by decide +kernel)

theorem noFibPrimeAt1481 : ¬ (Nat.fib 1481).Prime :=
  fibCompositeOfFastFibDivisor (n:=1481) (d:=11119349) (by decide +kernel)

theorem noFibPrimeAt1483 : ¬ (Nat.fib 1483).Prime :=
  fibCompositeOfFastFibDivisor (n:=1483) (d:=2016881) (by decide +kernel)

theorem noFibPrimeAt1487 : ¬ (Nat.fib 1487).Prime :=
  fibCompositeOfFastFibDivisor (n:=1487) (d:=16760408322193) (by decide +kernel)

theorem noFibPrimeAt1489 : ¬ (Nat.fib 1489).Prime :=
  fibCompositeOfFastFibDivisor (n:=1489) (d:=107209) (by decide +kernel)

theorem noFibPrimeAt1493 : ¬ (Nat.fib 1493).Prime :=
  fibCompositeOfFastFibDivisor (n:=1493) (d:=158922162297681344233923761752107956816928290909081) (by decide +kernel)

theorem noFibPrimeAt1499 : ¬ (Nat.fib 1499).Prime :=
  fibCompositeOfFastFibDivisor (n:=1499) (d:=17989) (by decide +kernel)

theorem noFibPrimeAt1511 : ¬ (Nat.fib 1511).Prime :=
  fibCompositeOfFastFibDivisor (n:=1511) (d:=445468358887160160479248162548281910795216820009) (by decide +kernel)

theorem noFibPrimeAt1523 : ¬ (Nat.fib 1523).Prime :=
  fibCompositeOfFastFibDivisor (n:=1523) (d:=56070769) (by decide +kernel)

theorem noFibPrimeAt1531 : ¬ (Nat.fib 1531).Prime :=
  fibCompositeOfFastFibDivisor (n:=1531) (d:=46582692857) (by decide +kernel)

theorem noFibPrimeAt1543 : ¬ (Nat.fib 1543).Prime := by
  have hcheck : fermatReject (Nat.fastFib 1543) 1543 (Nat.fastFib 1543) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 1543 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt1549 : ¬ (Nat.fib 1549).Prime :=
  fibCompositeOfFastFibDivisor (n:=1549) (d:=133213) (by decide +kernel)

theorem noFibPrimeAt1553 : ¬ (Nat.fib 1553).Prime :=
  fibCompositeOfFastFibDivisor (n:=1553) (d:=195677) (by decide +kernel)

theorem noFibPrimeAt1559 : ¬ (Nat.fib 1559).Prime :=
  fibCompositeOfFastFibDivisor (n:=1559) (d:=134918977) (by decide +kernel)

theorem noFibPrimeAt1567 : ¬ (Nat.fib 1567).Prime :=
  fibCompositeOfFastFibDivisor (n:=1567) (d:=6269) (by decide +kernel)

theorem noFibPrimeAt1571 : ¬ (Nat.fib 1571).Prime :=
  fibCompositeOfFastFibDivisor (n:=1571) (d:=12569) (by decide +kernel)

def primeIndexRange04 : List ℕ := [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571]

/-- All Fibonacci values in the interval 1471..1578 are composite. -/
theorem noFibPrimeRangeGroup04 {n : ℕ} (hnlo : 1471 ≤ n) (hnhi : n ≤ 1578) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange04 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange04]
  simp only [primeIndexRange04, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1471 hp
  · exact noFibPrimeAt1481 hp
  · exact noFibPrimeAt1483 hp
  · exact noFibPrimeAt1487 hp
  · exact noFibPrimeAt1489 hp
  · exact noFibPrimeAt1493 hp
  · exact noFibPrimeAt1499 hp
  · exact noFibPrimeAt1511 hp
  · exact noFibPrimeAt1523 hp
  · exact noFibPrimeAt1531 hp
  · exact noFibPrimeAt1543 hp
  · exact noFibPrimeAt1549 hp
  · exact noFibPrimeAt1553 hp
  · exact noFibPrimeAt1559 hp
  · exact noFibPrimeAt1567 hp
  · exact noFibPrimeAt1571 hp

end MathGacha
