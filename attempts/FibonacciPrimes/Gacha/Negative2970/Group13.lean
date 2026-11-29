import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt2591 : ¬ (Nat.fib 2591).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2591) 2591 (Nat.fastFib 2591) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2591 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2593 : ¬ (Nat.fib 2593).Prime := by
  have hcheck : fermatReject (Nat.fastFib 2593) 2593 (Nat.fastFib 2593) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 2593 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt2609 : ¬ (Nat.fib 2609).Prime :=
  fibCompositeOfFastFibDivisor (n:=2609) (d:=26826160657) (by decide +kernel)

theorem noFibPrimeAt2617 : ¬ (Nat.fib 2617).Prime :=
  fibCompositeOfFastFibDivisor (n:=2617) (d:=5233) (by decide +kernel)

theorem noFibPrimeAt2621 : ¬ (Nat.fib 2621).Prime :=
  fibCompositeOfFastFibDivisor (n:=2621) (d:=1739803602221) (by decide +kernel)

theorem noFibPrimeAt2633 : ¬ (Nat.fib 2633).Prime :=
  fibCompositeOfFastFibDivisor (n:=2633) (d:=15797) (by decide +kernel)

theorem noFibPrimeAt2647 : ¬ (Nat.fib 2647).Prime :=
  fibCompositeOfFastFibDivisor (n:=2647) (d:=37057) (by decide +kernel)

theorem noFibPrimeAt2657 : ¬ (Nat.fib 2657).Prime :=
  fibCompositeOfFastFibDivisor (n:=2657) (d:=16213013) (by decide +kernel)

theorem noFibPrimeAt2659 : ¬ (Nat.fib 2659).Prime :=
  fibCompositeOfFastFibDivisor (n:=2659) (d:=159541) (by decide +kernel)

theorem noFibPrimeAt2663 : ¬ (Nat.fib 2663).Prime :=
  fibCompositeOfFastFibDivisor (n:=2663) (d:=1171721) (by decide +kernel)

theorem noFibPrimeAt2671 : ¬ (Nat.fib 2671).Prime :=
  fibCompositeOfFastFibDivisor (n:=2671) (d:=357913) (by decide +kernel)

theorem noFibPrimeAt2677 : ¬ (Nat.fib 2677).Prime :=
  fibCompositeOfFastFibDivisor (n:=2677) (d:=10709) (by decide +kernel)

theorem noFibPrimeAt2683 : ¬ (Nat.fib 2683).Prime :=
  fibCompositeOfFastFibDivisor (n:=2683) (d:=16097) (by decide +kernel)

theorem noFibPrimeAt2687 : ¬ (Nat.fib 2687).Prime :=
  fibCompositeOfFastFibDivisor (n:=2687) (d:=2187217) (by decide +kernel)

theorem noFibPrimeAt2689 : ¬ (Nat.fib 2689).Prime :=
  fibCompositeOfFastFibDivisor (n:=2689) (d:=3182959869489932800788210258680174441) (by decide +kernel)

theorem noFibPrimeAt2693 : ¬ (Nat.fib 2693).Prime :=
  fibCompositeOfFastFibDivisor (n:=2693) (d:=48473) (by decide +kernel)

def primeIndexRange13 : List ℕ := [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693]

/-- All Fibonacci values in the interval 2591..2698 are composite. -/
theorem noFibPrimeRangeGroup13 {n : ℕ} (hnlo : 2591 ≤ n) (hnhi : n ≤ 2698) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange13 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange13]
  simp only [primeIndexRange13, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt2591 hp
  · exact noFibPrimeAt2593 hp
  · exact noFibPrimeAt2609 hp
  · exact noFibPrimeAt2617 hp
  · exact noFibPrimeAt2621 hp
  · exact noFibPrimeAt2633 hp
  · exact noFibPrimeAt2647 hp
  · exact noFibPrimeAt2657 hp
  · exact noFibPrimeAt2659 hp
  · exact noFibPrimeAt2663 hp
  · exact noFibPrimeAt2671 hp
  · exact noFibPrimeAt2677 hp
  · exact noFibPrimeAt2683 hp
  · exact noFibPrimeAt2687 hp
  · exact noFibPrimeAt2689 hp
  · exact noFibPrimeAt2693 hp

end MathGacha
