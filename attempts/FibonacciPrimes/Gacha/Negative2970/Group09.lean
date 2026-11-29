import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2081 : ¬ (Nat.fib 2081).Prime :=
  fibCompositeOfFastFibDivisor (n:=2081) (d:=297221676961540754998957931117) (by decide +kernel)

theorem noFibPrimeAt2083 : ¬ (Nat.fib 2083).Prime :=
  fibCompositeOfFastFibDivisor (n:=2083) (d:=533249) (by decide +kernel)

theorem noFibPrimeAt2087 : ¬ (Nat.fib 2087).Prime :=
  fibCompositeOfFastFibDivisor (n:=2087) (d:=250492060964797022810873281481202490910073901) (by decide +kernel)

theorem noFibPrimeAt2089 : ¬ (Nat.fib 2089).Prime :=
  fibCompositeOfFastFibDivisor (n:=2089) (d:=4177) (by decide +kernel)

theorem noFibPrimeAt2099 : ¬ (Nat.fib 2099).Prime :=
  fibCompositeOfFastFibDivisor (n:=2099) (d:=2885666189215725560620459387745833553) (by decide +kernel)

theorem noFibPrimeAt2111 : ¬ (Nat.fib 2111).Prime :=
  fibCompositeOfFastFibDivisor (n:=2111) (d:=81549529401055707107681) (by decide +kernel)

theorem noFibPrimeAt2113 : ¬ (Nat.fib 2113).Prime :=
  fibCompositeOfFastFibDivisor (n:=2113) (d:=118226439200153) (by decide +kernel)

theorem noFibPrimeAt2129 : ¬ (Nat.fib 2129).Prime :=
  fibCompositeOfFastFibDivisor (n:=2129) (d:=9428791717) (by decide +kernel)

theorem noFibPrimeAt2131 : ¬ (Nat.fib 2131).Prime :=
  fibCompositeOfFastFibDivisor (n:=2131) (d:=14358677) (by decide +kernel)

theorem noFibPrimeAt2137 : ¬ (Nat.fib 2137).Prime :=
  fibCompositeOfFastFibDivisor (n:=2137) (d:=4273) (by decide +kernel)

theorem noFibPrimeAt2141 : ¬ (Nat.fib 2141).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2141) 2141 (Nat.fastFib 2141) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2141 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2143 : ¬ (Nat.fib 2143).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2143) 2143 (Nat.fastFib 2143) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2143 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2153 : ¬ (Nat.fib 2153).Prime :=
  fibCompositeOfFastFibDivisor (n:=2153) (d:=317317113889553) (by decide +kernel)

theorem noFibPrimeAt2161 : ¬ (Nat.fib 2161).Prime :=
  fibCompositeOfFastFibDivisor (n:=2161) (d:=31481449) (by decide +kernel)

theorem noFibPrimeAt2179 : ¬ (Nat.fib 2179).Prime :=
  fibCompositeOfFastFibDivisor (n:=2179) (d:=4357) (by decide +kernel)

theorem noFibPrimeAt2203 : ¬ (Nat.fib 2203).Prime :=
  fibCompositeOfFastFibDivisor (n:=2203) (d:=19787425309) (by decide +kernel)

def primeIndexRange09 : List ℕ := [2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203]

/-- All Fibonacci values in the interval 2081..2206 are composite. -/
theorem noFibPrimeRangeGroup09 {n : ℕ} (hnlo : 2081 ≤ n) (hnhi : n ≤ 2206) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange09 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange09]
  simp only [primeIndexRange09, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2081 hp
  · exact noFibPrimeAt2083 hp
  · exact noFibPrimeAt2087 hp
  · exact noFibPrimeAt2089 hp
  · exact noFibPrimeAt2099 hp
  · exact noFibPrimeAt2111 hp
  · exact noFibPrimeAt2113 hp
  · exact noFibPrimeAt2129 hp
  · exact noFibPrimeAt2131 hp
  · exact noFibPrimeAt2137 hp
  · exact noFibPrimeAt2141 hp
  · exact noFibPrimeAt2143 hp
  · exact noFibPrimeAt2153 hp
  · exact noFibPrimeAt2161 hp
  · exact noFibPrimeAt2179 hp
  · exact noFibPrimeAt2203 hp

end MathGacha
