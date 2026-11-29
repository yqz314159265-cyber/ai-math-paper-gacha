import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1579 : ¬ (Nat.fib 1579).Prime :=
  fibCompositeOfFastFibDivisor (n:=1579) (d:=37235977) (by decide +kernel)

theorem noFibPrimeAt1583 : ¬ (Nat.fib 1583).Prime :=
  fibCompositeOfFastFibDivisor (n:=1583) (d:=9497) (by decide +kernel)

theorem noFibPrimeAt1597 : ¬ (Nat.fib 1597).Prime :=
  fibCompositeOfFastFibDivisor (n:=1597) (d:=11144839714262653068143078433637) (by decide +kernel)

theorem noFibPrimeAt1601 : ¬ (Nat.fib 1601).Prime :=
  fibCompositeOfFastFibDivisor (n:=1601) (d:=12348378932261) (by decide +kernel)

theorem noFibPrimeAt1607 : ¬ (Nat.fib 1607).Prime :=
  fibCompositeOfFastFibDivisor (n:=1607) (d:=151057) (by decide +kernel)

theorem noFibPrimeAt1609 : ¬ (Nat.fib 1609).Prime :=
  fibCompositeOfFastFibDivisor (n:=1609) (d:=3217) (by decide +kernel)

theorem noFibPrimeAt1613 : ¬ (Nat.fib 1613).Prime :=
  fibCompositeOfFastFibDivisor (n:=1613) (d:=9677) (by decide +kernel)

theorem noFibPrimeAt1619 : ¬ (Nat.fib 1619).Prime :=
  fibCompositeOfFastFibDivisor (n:=1619) (d:=79827644441) (by decide +kernel)

theorem noFibPrimeAt1621 : ¬ (Nat.fib 1621).Prime :=
  fibCompositeOfFastFibDivisor (n:=1621) (d:=223697) (by decide +kernel)

theorem noFibPrimeAt1627 : ¬ (Nat.fib 1627).Prime :=
  fibCompositeOfFastFibDivisor (n:=1627) (d:=3253) (by decide +kernel)

theorem noFibPrimeAt1637 : ¬ (Nat.fib 1637).Prime :=
  fibCompositeOfFastFibDivisor (n:=1637) (d:=14131063418369) (by decide +kernel)

theorem noFibPrimeAt1657 : ¬ (Nat.fib 1657).Prime :=
  fibCompositeOfFastFibDivisor (n:=1657) (d:=3313) (by decide +kernel)

theorem noFibPrimeAt1663 : ¬ (Nat.fib 1663).Prime :=
  fibCompositeOfFastFibDivisor (n:=1663) (d:=3751729) (by decide +kernel)

theorem noFibPrimeAt1667 : ¬ (Nat.fib 1667).Prime :=
  fibCompositeOfFastFibDivisor (n:=1667) (d:=134215974493) (by decide +kernel)

theorem noFibPrimeAt1669 : ¬ (Nat.fib 1669).Prime :=
  fibCompositeOfFastFibDivisor (n:=1669) (d:=169179853) (by decide +kernel)

theorem noFibPrimeAt1693 : ¬ (Nat.fib 1693).Prime :=
  fibCompositeOfFastFibDivisor (n:=1693) (d:=44017) (by decide +kernel)

def primeIndexRange05 : List ℕ := [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693]

/-- All Fibonacci values in the interval 1579..1696 are composite. -/
theorem noFibPrimeRangeGroup05 {n : ℕ} (hnlo : 1579 ≤ n) (hnhi : n ≤ 1696) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange05 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange05]
  simp only [primeIndexRange05, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1579 hp
  · exact noFibPrimeAt1583 hp
  · exact noFibPrimeAt1597 hp
  · exact noFibPrimeAt1601 hp
  · exact noFibPrimeAt1607 hp
  · exact noFibPrimeAt1609 hp
  · exact noFibPrimeAt1613 hp
  · exact noFibPrimeAt1619 hp
  · exact noFibPrimeAt1621 hp
  · exact noFibPrimeAt1627 hp
  · exact noFibPrimeAt1637 hp
  · exact noFibPrimeAt1657 hp
  · exact noFibPrimeAt1663 hp
  · exact noFibPrimeAt1667 hp
  · exact noFibPrimeAt1669 hp
  · exact noFibPrimeAt1693 hp

end MathGacha
