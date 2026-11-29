import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1327 : ¬ (Nat.fib 1327).Prime :=
  fibCompositeOfFastFibDivisor (n:=1327) (d:=5309) (by decide +kernel)

theorem noFibPrimeAt1361 : ¬ (Nat.fib 1361).Prime :=
  fibCompositeOfFastFibDivisor (n:=1361) (d:=29605206941) (by decide +kernel)

theorem noFibPrimeAt1367 : ¬ (Nat.fib 1367).Prime :=
  fibCompositeOfFastFibDivisor (n:=1367) (d:=23600761633114379785308959441) (by decide +kernel)

theorem noFibPrimeAt1373 : ¬ (Nat.fib 1373).Prime :=
  fibCompositeOfFastFibDivisor (n:=1373) (d:=1660628743985115694406751909133039664414423654917008893) (by decide +kernel)

theorem noFibPrimeAt1381 : ¬ (Nat.fib 1381).Prime :=
  fibCompositeOfFastFibDivisor (n:=1381) (d:=189705209) (by decide +kernel)

theorem noFibPrimeAt1399 : ¬ (Nat.fib 1399).Prime :=
  fibCompositeOfFastFibDivisor (n:=1399) (d:=2797) (by decide +kernel)

theorem noFibPrimeAt1409 : ¬ (Nat.fib 1409).Prime :=
  fibCompositeOfFastFibDivisor (n:=1409) (d:=5052673) (by decide +kernel)

theorem noFibPrimeAt1423 : ¬ (Nat.fib 1423).Prime :=
  fibCompositeOfFastFibDivisor (n:=1423) (d:=12854269213) (by decide +kernel)

theorem noFibPrimeAt1427 : ¬ (Nat.fib 1427).Prime :=
  fibCompositeOfFastFibDivisor (n:=1427) (d:=7394713) (by decide +kernel)

theorem noFibPrimeAt1429 : ¬ (Nat.fib 1429).Prime :=
  fibCompositeOfFastFibDivisor (n:=1429) (d:=2857) (by decide +kernel)

theorem noFibPrimeAt1433 : ¬ (Nat.fib 1433).Prime :=
  fibCompositeOfFastFibDivisor (n:=1433) (d:=581797) (by decide +kernel)

theorem noFibPrimeAt1439 : ¬ (Nat.fib 1439).Prime :=
  fibCompositeOfFastFibDivisor (n:=1439) (d:=39330749) (by decide +kernel)

theorem noFibPrimeAt1447 : ¬ (Nat.fib 1447).Prime :=
  fibCompositeOfFastFibDivisor (n:=1447) (d:=91479341) (by decide +kernel)

theorem noFibPrimeAt1451 : ¬ (Nat.fib 1451).Prime :=
  fibCompositeOfFastFibDivisor (n:=1451) (d:=49333) (by decide +kernel)

theorem noFibPrimeAt1453 : ¬ (Nat.fib 1453).Prime :=
  fibCompositeOfFastFibDivisor (n:=1453) (d:=13067284222248951203625402199798223462869795253) (by decide +kernel)

theorem noFibPrimeAt1459 : ¬ (Nat.fib 1459).Prime :=
  fibCompositeOfFastFibDivisor (n:=1459) (d:=2917) (by decide +kernel)

def primeIndexRange03 : List ℕ := [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459]

/-- All Fibonacci values in the interval 1327..1470 are composite. -/
theorem noFibPrimeRangeGroup03 {n : ℕ} (hnlo : 1327 ≤ n) (hnhi : n ≤ 1470) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange03 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange03]
  simp only [primeIndexRange03, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1327 hp
  · exact noFibPrimeAt1361 hp
  · exact noFibPrimeAt1367 hp
  · exact noFibPrimeAt1373 hp
  · exact noFibPrimeAt1381 hp
  · exact noFibPrimeAt1399 hp
  · exact noFibPrimeAt1409 hp
  · exact noFibPrimeAt1423 hp
  · exact noFibPrimeAt1427 hp
  · exact noFibPrimeAt1429 hp
  · exact noFibPrimeAt1433 hp
  · exact noFibPrimeAt1439 hp
  · exact noFibPrimeAt1447 hp
  · exact noFibPrimeAt1451 hp
  · exact noFibPrimeAt1453 hp
  · exact noFibPrimeAt1459 hp

end MathGacha
