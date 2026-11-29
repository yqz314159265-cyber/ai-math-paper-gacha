import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1951 : ¬ (Nat.fib 1951).Prime :=
  fibCompositeOfFastFibDivisor (n:=1951) (d:=35117) (by decide +kernel)

theorem noFibPrimeAt1973 : ¬ (Nat.fib 1973).Prime :=
  fibCompositeOfFastFibDivisor (n:=1973) (d:=2758253) (by decide +kernel)

theorem noFibPrimeAt1979 : ¬ (Nat.fib 1979).Prime :=
  fibCompositeOfFastFibDivisor (n:=1979) (d:=20757919503709) (by decide +kernel)

theorem noFibPrimeAt1987 : ¬ (Nat.fib 1987).Prime :=
  fibCompositeOfFastFibDivisor (n:=1987) (d:=13248719411197) (by decide +kernel)

theorem noFibPrimeAt1993 : ¬ (Nat.fib 1993).Prime :=
  fibCompositeOfFastFibDivisor (n:=1993) (d:=478321) (by decide +kernel)

theorem noFibPrimeAt1997 : ¬ (Nat.fib 1997).Prime :=
  fibCompositeOfFastFibDivisor (n:=1997) (d:=6217875683186937005424197) (by decide +kernel)

theorem noFibPrimeAt1999 : ¬ (Nat.fib 1999).Prime :=
  fibCompositeOfFastFibDivisor (n:=1999) (d:=19229004689) (by decide +kernel)

theorem noFibPrimeAt2003 : ¬ (Nat.fib 2003).Prime :=
  fibCompositeOfFastFibDivisor (n:=2003) (d:=9245488177073) (by decide +kernel)

theorem noFibPrimeAt2011 : ¬ (Nat.fib 2011).Prime :=
  fibCompositeOfFastFibDivisor (n:=2011) (d:=3044653) (by decide +kernel)

theorem noFibPrimeAt2017 : ¬ (Nat.fib 2017).Prime :=
  fibCompositeOfFastFibDivisor (n:=2017) (d:=833263537298228663849) (by decide +kernel)

theorem noFibPrimeAt2027 : ¬ (Nat.fib 2027).Prime :=
  fibCompositeOfFastFibDivisor (n:=2027) (d:=121621) (by decide +kernel)

theorem noFibPrimeAt2029 : ¬ (Nat.fib 2029).Prime :=
  fibCompositeOfFastFibDivisor (n:=2029) (d:=4057) (by decide +kernel)

theorem noFibPrimeAt2039 : ¬ (Nat.fib 2039).Prime :=
  fibCompositeOfFastFibDivisor (n:=2039) (d:=54759914141) (by decide +kernel)

theorem noFibPrimeAt2053 : ¬ (Nat.fib 2053).Prime :=
  fibCompositeOfFastFibDivisor (n:=2053) (d:=328481) (by decide +kernel)

theorem noFibPrimeAt2063 : ¬ (Nat.fib 2063).Prime :=
  fibCompositeOfFastFibDivisor (n:=2063) (d:=30614921) (by decide +kernel)

theorem noFibPrimeAt2069 : ¬ (Nat.fib 2069).Prime :=
  fibCompositeOfFastFibDivisor (n:=2069) (d:=317452927433531934454400281897) (by decide +kernel)

def primeIndexRange08 : List ℕ := [1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069]

/-- All Fibonacci values in the interval 1951..2080 are composite. -/
theorem noFibPrimeRangeGroup08 {n : ℕ} (hnlo : 1951 ≤ n) (hnhi : n ≤ 2080) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange08 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange08]
  simp only [primeIndexRange08, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1951 hp
  · exact noFibPrimeAt1973 hp
  · exact noFibPrimeAt1979 hp
  · exact noFibPrimeAt1987 hp
  · exact noFibPrimeAt1993 hp
  · exact noFibPrimeAt1997 hp
  · exact noFibPrimeAt1999 hp
  · exact noFibPrimeAt2003 hp
  · exact noFibPrimeAt2011 hp
  · exact noFibPrimeAt2017 hp
  · exact noFibPrimeAt2027 hp
  · exact noFibPrimeAt2029 hp
  · exact noFibPrimeAt2039 hp
  · exact noFibPrimeAt2053 hp
  · exact noFibPrimeAt2063 hp
  · exact noFibPrimeAt2069 hp

end MathGacha
