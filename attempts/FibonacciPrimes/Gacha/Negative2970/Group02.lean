import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1229 : ¬ (Nat.fib 1229).Prime :=
  fibCompositeOfFastFibDivisor (n:=1229) (d:=133806106229561) (by decide +kernel)

theorem noFibPrimeAt1231 : ¬ (Nat.fib 1231).Prime :=
  fibCompositeOfFastFibDivisor (n:=1231) (d:=59482830935187123166942554591028067918126168713) (by decide +kernel)

theorem noFibPrimeAt1237 : ¬ (Nat.fib 1237).Prime :=
  fibCompositeOfFastFibDivisor (n:=1237) (d:=2473) (by decide +kernel)

theorem noFibPrimeAt1249 : ¬ (Nat.fib 1249).Prime :=
  fibCompositeOfFastFibDivisor (n:=1249) (d:=182353) (by decide +kernel)

theorem noFibPrimeAt1259 : ¬ (Nat.fib 1259).Prime :=
  fibCompositeOfFastFibDivisor (n:=1259) (d:=28153153906621) (by decide +kernel)

theorem noFibPrimeAt1277 : ¬ (Nat.fib 1277).Prime :=
  fibCompositeOfFastFibDivisor (n:=1277) (d:=933793481) (by decide +kernel)

theorem noFibPrimeAt1279 : ¬ (Nat.fib 1279).Prime :=
  fibCompositeOfFastFibDivisor (n:=1279) (d:=2557) (by decide +kernel)

theorem noFibPrimeAt1283 : ¬ (Nat.fib 1283).Prime :=
  fibCompositeOfFastFibDivisor (n:=1283) (d:=410561) (by decide +kernel)

theorem noFibPrimeAt1289 : ¬ (Nat.fib 1289).Prime :=
  fibCompositeOfFastFibDivisor (n:=1289) (d:=41215526627513981) (by decide +kernel)

theorem noFibPrimeAt1291 : ¬ (Nat.fib 1291).Prime :=
  fibCompositeOfFastFibDivisor (n:=1291) (d:=2668675157) (by decide +kernel)

theorem noFibPrimeAt1297 : ¬ (Nat.fib 1297).Prime :=
  fibCompositeOfFastFibDivisor (n:=1297) (d:=2593) (by decide +kernel)

theorem noFibPrimeAt1301 : ¬ (Nat.fib 1301).Prime :=
  fibCompositeOfFastFibDivisor (n:=1301) (d:=6400921) (by decide +kernel)

theorem noFibPrimeAt1303 : ¬ (Nat.fib 1303).Prime :=
  fibCompositeOfFastFibDivisor (n:=1303) (d:=7817) (by decide +kernel)

theorem noFibPrimeAt1307 : ¬ (Nat.fib 1307).Prime :=
  fibCompositeOfFastFibDivisor (n:=1307) (d:=26141) (by decide +kernel)

theorem noFibPrimeAt1319 : ¬ (Nat.fib 1319).Prime :=
  fibCompositeOfFastFibDivisor (n:=1319) (d:=1010353) (by decide +kernel)

theorem noFibPrimeAt1321 : ¬ (Nat.fib 1321).Prime :=
  fibCompositeOfFastFibDivisor (n:=1321) (d:=18493) (by decide +kernel)

def primeIndexRange02 : List ℕ := [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321]

/-- All Fibonacci values in the interval 1229..1326 are composite. -/
theorem noFibPrimeRangeGroup02 {n : ℕ} (hnlo : 1229 ≤ n) (hnhi : n ≤ 1326) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange02 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange02]
  simp only [primeIndexRange02, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1229 hp
  · exact noFibPrimeAt1231 hp
  · exact noFibPrimeAt1237 hp
  · exact noFibPrimeAt1249 hp
  · exact noFibPrimeAt1259 hp
  · exact noFibPrimeAt1277 hp
  · exact noFibPrimeAt1279 hp
  · exact noFibPrimeAt1283 hp
  · exact noFibPrimeAt1289 hp
  · exact noFibPrimeAt1291 hp
  · exact noFibPrimeAt1297 hp
  · exact noFibPrimeAt1301 hp
  · exact noFibPrimeAt1303 hp
  · exact noFibPrimeAt1307 hp
  · exact noFibPrimeAt1319 hp
  · exact noFibPrimeAt1321 hp

end MathGacha
