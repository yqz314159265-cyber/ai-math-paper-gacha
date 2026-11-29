import Gacha.PrefixFermat

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

/-- A proper divisor of a fast Fibonacci value rules out primality. -/
theorem fibCompositeOfFastFibDivisor {n d : ℕ}
    (h : 1 < d ∧ d < Nat.fastFib n ∧ Nat.fastFib n % d = 0) :
    ¬ (Nat.fib n).Prime := by
  have hdiv : d ∣ Nat.fib n := by
    rw [← Nat.fastFib_eq]
    exact Nat.dvd_of_mod_eq_zero h.2.2
  have hbig : d < Nat.fib n := by
    rw [← Nat.fastFib_eq]
    exact h.2.1
  intro hp
  rcases (Nat.dvd_prime hp).mp hdiv with hone | heq
  · exact (ne_of_gt h.1) hone
  · exact (ne_of_lt hbig) heq

theorem noFibPrimeAt1009 : ¬ (Nat.fib 1009).Prime :=
  fibCompositeOfFastFibDivisor (n:=1009) (d:=2017) (by decide +kernel)

theorem noFibPrimeAt1013 : ¬ (Nat.fib 1013).Prime :=
  fibCompositeOfFastFibDivisor (n:=1013) (d:=4374133) (by decide +kernel)

theorem noFibPrimeAt1019 : ¬ (Nat.fib 1019).Prime :=
  fibCompositeOfFastFibDivisor (n:=1019) (d:=44006533) (by decide +kernel)

theorem noFibPrimeAt1021 : ¬ (Nat.fib 1021).Prime :=
  fibCompositeOfFastFibDivisor (n:=1021) (d:=14293) (by decide +kernel)

theorem noFibPrimeAt1031 : ¬ (Nat.fib 1031).Prime :=
  fibCompositeOfFastFibDivisor (n:=1031) (d:=35404541) (by decide +kernel)

theorem noFibPrimeAt1033 : ¬ (Nat.fib 1033).Prime :=
  fibCompositeOfFastFibDivisor (n:=1033) (d:=20308781) (by decide +kernel)

theorem noFibPrimeAt1039 : ¬ (Nat.fib 1039).Prime :=
  fibCompositeOfFastFibDivisor (n:=1039) (d:=8457461) (by decide +kernel)

theorem noFibPrimeAt1049 : ¬ (Nat.fib 1049).Prime :=
  fibCompositeOfFastFibDivisor (n:=1049) (d:=84872012481121) (by decide +kernel)

theorem noFibPrimeAt1051 : ¬ (Nat.fib 1051).Prime :=
  fibCompositeOfFastFibDivisor (n:=1051) (d:=116035312373) (by decide +kernel)

theorem noFibPrimeAt1061 : ¬ (Nat.fib 1061).Prime :=
  fibCompositeOfFastFibDivisor (n:=1061) (d:=93514417) (by decide +kernel)

theorem noFibPrimeAt1063 : ¬ (Nat.fib 1063).Prime :=
  fibCompositeOfFastFibDivisor (n:=1063) (d:=224221020017) (by decide +kernel)

theorem noFibPrimeAt1069 : ¬ (Nat.fib 1069).Prime :=
  fibCompositeOfFastFibDivisor (n:=1069) (d:=2137) (by decide +kernel)

theorem noFibPrimeAt1087 : ¬ (Nat.fib 1087).Prime :=
  fibCompositeOfFastFibDivisor (n:=1087) (d:=4349) (by decide +kernel)

theorem noFibPrimeAt1091 : ¬ (Nat.fib 1091).Prime :=
  fibCompositeOfFastFibDivisor (n:=1091) (d:=13126104546421803634380630263104078519429043694065692605495299885243873) (by decide +kernel)

theorem noFibPrimeAt1093 : ¬ (Nat.fib 1093).Prime :=
  fibCompositeOfFastFibDivisor (n:=1093) (d:=17489) (by decide +kernel)

theorem noFibPrimeAt1097 : ¬ (Nat.fib 1097).Prime :=
  fibCompositeOfFastFibDivisor (n:=1097) (d:=243533) (by decide +kernel)

def primeIndexRange00 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]

/-- All Fibonacci values in the interval 1001..1102 are composite. -/
theorem noFibPrimeRangeGroup00 {n : ℕ} (hnlo : 1001 ≤ n) (hnhi : n ≤ 1102) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange00 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange00]
  simp only [primeIndexRange00, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1009 hp
  · exact noFibPrimeAt1013 hp
  · exact noFibPrimeAt1019 hp
  · exact noFibPrimeAt1021 hp
  · exact noFibPrimeAt1031 hp
  · exact noFibPrimeAt1033 hp
  · exact noFibPrimeAt1039 hp
  · exact noFibPrimeAt1049 hp
  · exact noFibPrimeAt1051 hp
  · exact noFibPrimeAt1061 hp
  · exact noFibPrimeAt1063 hp
  · exact noFibPrimeAt1069 hp
  · exact noFibPrimeAt1087 hp
  · exact noFibPrimeAt1091 hp
  · exact noFibPrimeAt1093 hp
  · exact noFibPrimeAt1097 hp

end MathGacha
