import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1103 : ¬ (Nat.fib 1103).Prime :=
  fibCompositeOfFastFibDivisor (n:=1103) (d:=72797) (by decide +kernel)

theorem noFibPrimeAt1109 : ¬ (Nat.fib 1109).Prime :=
  fibCompositeOfFastFibDivisor (n:=1109) (d:=29095502201) (by decide +kernel)

theorem noFibPrimeAt1117 : ¬ (Nat.fib 1117).Prime :=
  fibCompositeOfFastFibDivisor (n:=1117) (d:=20166317) (by decide +kernel)

theorem noFibPrimeAt1123 : ¬ (Nat.fib 1123).Prime :=
  fibCompositeOfFastFibDivisor (n:=1123) (d:=6737) (by decide +kernel)

theorem noFibPrimeAt1129 : ¬ (Nat.fib 1129).Prime :=
  fibCompositeOfFastFibDivisor (n:=1129) (d:=9168843087905453) (by decide +kernel)

theorem noFibPrimeAt1151 : ¬ (Nat.fib 1151).Prime :=
  fibCompositeOfFastFibDivisor (n:=1151) (d:=23021) (by decide +kernel)

theorem noFibPrimeAt1153 : ¬ (Nat.fib 1153).Prime :=
  fibCompositeOfFastFibDivisor (n:=1153) (d:=6917) (by decide +kernel)

theorem noFibPrimeAt1163 : ¬ (Nat.fib 1163).Prime :=
  fibCompositeOfFastFibDivisor (n:=1163) (d:=134909) (by decide +kernel)

theorem noFibPrimeAt1171 : ¬ (Nat.fib 1171).Prime :=
  fibCompositeOfFastFibDivisor (n:=1171) (d:=114757) (by decide +kernel)

theorem noFibPrimeAt1181 : ¬ (Nat.fib 1181).Prime :=
  fibCompositeOfFastFibDivisor (n:=1181) (d:=5453857) (by decide +kernel)

theorem noFibPrimeAt1187 : ¬ (Nat.fib 1187).Prime :=
  fibCompositeOfFastFibDivisor (n:=1187) (d:=3427272581) (by decide +kernel)

theorem noFibPrimeAt1193 : ¬ (Nat.fib 1193).Prime :=
  fibCompositeOfFastFibDivisor (n:=1193) (d:=2756569661) (by decide +kernel)

theorem noFibPrimeAt1201 : ¬ (Nat.fib 1201).Prime :=
  fibCompositeOfFastFibDivisor (n:=1201) (d:=1169173501) (by decide +kernel)

theorem noFibPrimeAt1213 : ¬ (Nat.fib 1213).Prime :=
  fibCompositeOfFastFibDivisor (n:=1213) (d:=43669) (by decide +kernel)

theorem noFibPrimeAt1217 : ¬ (Nat.fib 1217).Prime :=
  fibCompositeOfFastFibDivisor (n:=1217) (d:=53549) (by decide +kernel)

theorem noFibPrimeAt1223 : ¬ (Nat.fib 1223).Prime :=
  fibCompositeOfFastFibDivisor (n:=1223) (d:=250626653357000176109507458647263846240161438143339215342835761187616181) (by decide +kernel)

def primeIndexRange01 : List ℕ := [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

/-- All Fibonacci values in the interval 1103..1228 are composite. -/
theorem noFibPrimeRangeGroup01 {n : ℕ} (hnlo : 1103 ≤ n) (hnhi : n ≤ 1228) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange01 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange01]
  simp only [primeIndexRange01, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1103 hp
  · exact noFibPrimeAt1109 hp
  · exact noFibPrimeAt1117 hp
  · exact noFibPrimeAt1123 hp
  · exact noFibPrimeAt1129 hp
  · exact noFibPrimeAt1151 hp
  · exact noFibPrimeAt1153 hp
  · exact noFibPrimeAt1163 hp
  · exact noFibPrimeAt1171 hp
  · exact noFibPrimeAt1181 hp
  · exact noFibPrimeAt1187 hp
  · exact noFibPrimeAt1193 hp
  · exact noFibPrimeAt1201 hp
  · exact noFibPrimeAt1213 hp
  · exact noFibPrimeAt1217 hp
  · exact noFibPrimeAt1223 hp

end MathGacha
