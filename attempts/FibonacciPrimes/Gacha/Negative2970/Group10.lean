import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2207 : ¬ (Nat.fib 2207).Prime :=
  fibCompositeOfFastFibDivisor (n:=2207) (d:=4546155272689421) (by decide +kernel)

theorem noFibPrimeAt2213 : ¬ (Nat.fib 2213).Prime :=
  fibCompositeOfFastFibDivisor (n:=2213) (d:=5036256881) (by decide +kernel)

theorem noFibPrimeAt2221 : ¬ (Nat.fib 2221).Prime :=
  fibCompositeOfFastFibDivisor (n:=2221) (d:=2882857) (by decide +kernel)

theorem noFibPrimeAt2237 : ¬ (Nat.fib 2237).Prime :=
  fibCompositeOfFastFibDivisor (n:=2237) (d:=423732541) (by decide +kernel)

theorem noFibPrimeAt2239 : ¬ (Nat.fib 2239).Prime :=
  fibCompositeOfFastFibDivisor (n:=2239) (d:=134341) (by decide +kernel)

theorem noFibPrimeAt2243 : ¬ (Nat.fib 2243).Prime :=
  fibCompositeOfFastFibDivisor (n:=2243) (d:=125823329) (by decide +kernel)

theorem noFibPrimeAt2251 : ¬ (Nat.fib 2251).Prime :=
  fibCompositeOfFastFibDivisor (n:=2251) (d:=58769913857) (by decide +kernel)

theorem noFibPrimeAt2267 : ¬ (Nat.fib 2267).Prime :=
  fibCompositeOfFastFibDivisor (n:=2267) (d:=17487637) (by decide +kernel)

theorem noFibPrimeAt2269 : ¬ (Nat.fib 2269).Prime :=
  fibCompositeOfFastFibDivisor (n:=2269) (d:=151582085025942075782764011390910170942578173367641) (by decide +kernel)

theorem noFibPrimeAt2273 : ¬ (Nat.fib 2273).Prime :=
  fibCompositeOfFastFibDivisor (n:=2273) (d:=2877617) (by decide +kernel)

theorem noFibPrimeAt2281 : ¬ (Nat.fib 2281).Prime :=
  fibCompositeOfFastFibDivisor (n:=2281) (d:=46106540876609) (by decide +kernel)

theorem noFibPrimeAt2287 : ¬ (Nat.fib 2287).Prime :=
  fibCompositeOfFastFibDivisor (n:=2287) (d:=119687857) (by decide +kernel)

theorem noFibPrimeAt2293 : ¬ (Nat.fib 2293).Prime :=
  fibCompositeOfFastFibDivisor (n:=2293) (d:=13757) (by decide +kernel)

theorem noFibPrimeAt2297 : ¬ (Nat.fib 2297).Prime :=
  fibCompositeOfFastFibDivisor (n:=2297) (d:=45202741056653) (by decide +kernel)

theorem noFibPrimeAt2309 : ¬ (Nat.fib 2309).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2309) 2309 (Nat.fastFib 2309) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2309 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2311 : ¬ (Nat.fib 2311).Prime :=
  fibCompositeOfFastFibDivisor (n:=2311) (d:=32353) (by decide +kernel)

def primeIndexRange10 : List ℕ := [2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311]

/-- All Fibonacci values in the interval 2207..2332 are composite. -/
theorem noFibPrimeRangeGroup10 {n : ℕ} (hnlo : 2207 ≤ n) (hnhi : n ≤ 2332) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange10 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange10]
  simp only [primeIndexRange10, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2207 hp
  · exact noFibPrimeAt2213 hp
  · exact noFibPrimeAt2221 hp
  · exact noFibPrimeAt2237 hp
  · exact noFibPrimeAt2239 hp
  · exact noFibPrimeAt2243 hp
  · exact noFibPrimeAt2251 hp
  · exact noFibPrimeAt2267 hp
  · exact noFibPrimeAt2269 hp
  · exact noFibPrimeAt2273 hp
  · exact noFibPrimeAt2281 hp
  · exact noFibPrimeAt2287 hp
  · exact noFibPrimeAt2293 hp
  · exact noFibPrimeAt2297 hp
  · exact noFibPrimeAt2309 hp
  · exact noFibPrimeAt2311 hp

end MathGacha
