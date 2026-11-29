import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2699 : ¬ (Nat.fib 2699).Prime :=
  fibCompositeOfFastFibDivisor (n:=2699) (d:=16193) (by decide +kernel)

theorem noFibPrimeAt2707 : ¬ (Nat.fib 2707).Prime :=
  fibCompositeOfFastFibDivisor (n:=2707) (d:=5413) (by decide +kernel)

theorem noFibPrimeAt2711 : ¬ (Nat.fib 2711).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2711) 2711 (Nat.fastFib 2711) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2711 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2713 : ¬ (Nat.fib 2713).Prime :=
  fibCompositeOfFastFibDivisor (n:=2713) (d:=2186677) (by decide +kernel)

theorem noFibPrimeAt2719 : ¬ (Nat.fib 2719).Prime :=
  fibCompositeOfFastFibDivisor (n:=2719) (d:=5437) (by decide +kernel)

theorem noFibPrimeAt2729 : ¬ (Nat.fib 2729).Prime :=
  fibCompositeOfFastFibDivisor (n:=2729) (d:=32749) (by decide +kernel)

theorem noFibPrimeAt2731 : ¬ (Nat.fib 2731).Prime :=
  fibCompositeOfFastFibDivisor (n:=2731) (d:=731909) (by decide +kernel)

theorem noFibPrimeAt2741 : ¬ (Nat.fib 2741).Prime :=
  fibCompositeOfFastFibDivisor (n:=2741) (d:=21929) (by decide +kernel)

theorem noFibPrimeAt2749 : ¬ (Nat.fib 2749).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2749) 2749 (Nat.fastFib 2749) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2749 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2753 : ¬ (Nat.fib 2753).Prime :=
  fibCompositeOfFastFibDivisor (n:=2753) (d:=55061) (by decide +kernel)

theorem noFibPrimeAt2767 : ¬ (Nat.fib 2767).Prime :=
  fibCompositeOfFastFibDivisor (n:=2767) (d:=1643597) (by decide +kernel)

theorem noFibPrimeAt2777 : ¬ (Nat.fib 2777).Prime :=
  fibCompositeOfFastFibDivisor (n:=2777) (d:=16246433057) (by decide +kernel)

theorem noFibPrimeAt2789 : ¬ (Nat.fib 2789).Prime :=
  fibCompositeOfFastFibDivisor (n:=2789) (d:=32983257684028328069860589986686629) (by decide +kernel)

theorem noFibPrimeAt2791 : ¬ (Nat.fib 2791).Prime :=
  fibCompositeOfFastFibDivisor (n:=2791) (d:=1557377) (by decide +kernel)

theorem noFibPrimeAt2797 : ¬ (Nat.fib 2797).Prime :=
  fibCompositeOfFastFibDivisor (n:=2797) (d:=620933) (by decide +kernel)

theorem noFibPrimeAt2801 : ¬ (Nat.fib 2801).Prime :=
  fibCompositeOfFastFibDivisor (n:=2801) (d:=157024061) (by decide +kernel)

def primeIndexRange14 : List ℕ := [2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801]

/-- All Fibonacci values in the interval 2699..2802 are composite. -/
theorem noFibPrimeRangeGroup14 {n : ℕ} (hnlo : 2699 ≤ n) (hnhi : n ≤ 2802) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange14 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange14]
  simp only [primeIndexRange14, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2699 hp
  · exact noFibPrimeAt2707 hp
  · exact noFibPrimeAt2711 hp
  · exact noFibPrimeAt2713 hp
  · exact noFibPrimeAt2719 hp
  · exact noFibPrimeAt2729 hp
  · exact noFibPrimeAt2731 hp
  · exact noFibPrimeAt2741 hp
  · exact noFibPrimeAt2749 hp
  · exact noFibPrimeAt2753 hp
  · exact noFibPrimeAt2767 hp
  · exact noFibPrimeAt2777 hp
  · exact noFibPrimeAt2789 hp
  · exact noFibPrimeAt2791 hp
  · exact noFibPrimeAt2797 hp
  · exact noFibPrimeAt2801 hp

end MathGacha
