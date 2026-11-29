import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2803 : ¬ (Nat.fib 2803).Prime :=
  fibCompositeOfFastFibDivisor (n:=2803) (d:=8097870694122404929) (by decide +kernel)

theorem noFibPrimeAt2819 : ¬ (Nat.fib 2819).Prime :=
  fibCompositeOfFastFibDivisor (n:=2819) (d:=580173228699562474692169757) (by decide +kernel)

theorem noFibPrimeAt2833 : ¬ (Nat.fib 2833).Prime :=
  fibCompositeOfFastFibDivisor (n:=2833) (d:=50993) (by decide +kernel)

theorem noFibPrimeAt2837 : ¬ (Nat.fib 2837).Prime :=
  fibCompositeOfFastFibDivisor (n:=2837) (d:=919189) (by decide +kernel)

theorem noFibPrimeAt2843 : ¬ (Nat.fib 2843).Prime :=
  fibCompositeOfFastFibDivisor (n:=2843) (d:=152101511914550909) (by decide +kernel)

theorem noFibPrimeAt2851 : ¬ (Nat.fib 2851).Prime :=
  fibCompositeOfFastFibDivisor (n:=2851) (d:=14868270374656179113) (by decide +kernel)

theorem noFibPrimeAt2857 : ¬ (Nat.fib 2857).Prime :=
  fibCompositeOfFastFibDivisor (n:=2857) (d:=114281) (by decide +kernel)

theorem noFibPrimeAt2861 : ¬ (Nat.fib 2861).Prime :=
  fibCompositeOfFastFibDivisor (n:=2861) (d:=1167289) (by decide +kernel)

theorem noFibPrimeAt2879 : ¬ (Nat.fib 2879).Prime :=
  fibCompositeOfFastFibDivisor (n:=2879) (d:=264522521) (by decide +kernel)

theorem noFibPrimeAt2887 : ¬ (Nat.fib 2887).Prime :=
  fibCompositeOfFastFibDivisor (n:=2887) (d:=11549) (by decide +kernel)

theorem noFibPrimeAt2897 : ¬ (Nat.fib 2897).Prime :=
  fibCompositeOfFastFibDivisor (n:=2897) (d:=55778837) (by decide +kernel)

theorem noFibPrimeAt2903 : ¬ (Nat.fib 2903).Prime :=
  fibCompositeOfFastFibDivisor (n:=2903) (d:=58061) (by decide +kernel)

theorem noFibPrimeAt2909 : ¬ (Nat.fib 2909).Prime :=
  fibCompositeOfFastFibDivisor (n:=2909) (d:=93089) (by decide +kernel)

theorem noFibPrimeAt2917 : ¬ (Nat.fib 2917).Prime :=
  fibCompositeOfFastFibDivisor (n:=2917) (d:=116681) (by decide +kernel)

theorem noFibPrimeAt2927 : ¬ (Nat.fib 2927).Prime :=
  fibCompositeOfFastFibDivisor (n:=2927) (d:=8963703341) (by decide +kernel)

theorem noFibPrimeAt2939 : ¬ (Nat.fib 2939).Prime :=
  fibCompositeOfFastFibDivisor (n:=2939) (d:=213137359891115097078751633) (by decide +kernel)

def primeIndexRange15 : List ℕ := [2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939]

/-- All Fibonacci values in the interval 2803..2952 are composite. -/
theorem noFibPrimeRangeGroup15 {n : ℕ} (hnlo : 2803 ≤ n) (hnhi : n ≤ 2952) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange15 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange15]
  simp only [primeIndexRange15, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2803 hp
  · exact noFibPrimeAt2819 hp
  · exact noFibPrimeAt2833 hp
  · exact noFibPrimeAt2837 hp
  · exact noFibPrimeAt2843 hp
  · exact noFibPrimeAt2851 hp
  · exact noFibPrimeAt2857 hp
  · exact noFibPrimeAt2861 hp
  · exact noFibPrimeAt2879 hp
  · exact noFibPrimeAt2887 hp
  · exact noFibPrimeAt2897 hp
  · exact noFibPrimeAt2903 hp
  · exact noFibPrimeAt2909 hp
  · exact noFibPrimeAt2917 hp
  · exact noFibPrimeAt2927 hp
  · exact noFibPrimeAt2939 hp

end MathGacha
