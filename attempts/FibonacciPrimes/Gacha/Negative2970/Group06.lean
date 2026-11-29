import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1697 : ¬ (Nat.fib 1697).Prime :=
  fibCompositeOfFastFibDivisor (n:=1697) (d:=15728746321) (by decide +kernel)

theorem noFibPrimeAt1699 : ¬ (Nat.fib 1699).Prime :=
  fibCompositeOfFastFibDivisor (n:=1699) (d:=10193) (by decide +kernel)

theorem noFibPrimeAt1709 : ¬ (Nat.fib 1709).Prime :=
  fibCompositeOfFastFibDivisor (n:=1709) (d:=190101891523194401) (by decide +kernel)

theorem noFibPrimeAt1721 : ¬ (Nat.fib 1721).Prime :=
  fibCompositeOfFastFibDivisor (n:=1721) (d:=2643071134059286957230390570001873) (by decide +kernel)

theorem noFibPrimeAt1723 : ¬ (Nat.fib 1723).Prime :=
  fibCompositeOfFastFibDivisor (n:=1723) (d:=837377) (by decide +kernel)

theorem noFibPrimeAt1733 : ¬ (Nat.fib 1733).Prime :=
  fibCompositeOfFastFibDivisor (n:=1733) (d:=227020784295095117814792847786647152126874717673) (by decide +kernel)

theorem noFibPrimeAt1741 : ¬ (Nat.fib 1741).Prime := by
  have hcheck : fermatReject (Nat.fastFib 1741) 1741 (Nat.fastFib 1741) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 1741 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt1747 : ¬ (Nat.fib 1747).Prime :=
  fibCompositeOfFastFibDivisor (n:=1747) (d:=95759411919557917) (by decide +kernel)

theorem noFibPrimeAt1753 : ¬ (Nat.fib 1753).Prime :=
  fibCompositeOfFastFibDivisor (n:=1753) (d:=44035361) (by decide +kernel)

theorem noFibPrimeAt1759 : ¬ (Nat.fib 1759).Prime :=
  fibCompositeOfFastFibDivisor (n:=1759) (d:=3517) (by decide +kernel)

theorem noFibPrimeAt1777 : ¬ (Nat.fib 1777).Prime :=
  fibCompositeOfFastFibDivisor (n:=1777) (d:=7109) (by decide +kernel)

theorem noFibPrimeAt1783 : ¬ (Nat.fib 1783).Prime :=
  fibCompositeOfFastFibDivisor (n:=1783) (d:=222457777) (by decide +kernel)

theorem noFibPrimeAt1787 : ¬ (Nat.fib 1787).Prime :=
  fibCompositeOfFastFibDivisor (n:=1787) (d:=185849) (by decide +kernel)

theorem noFibPrimeAt1789 : ¬ (Nat.fib 1789).Prime :=
  fibCompositeOfFastFibDivisor (n:=1789) (d:=10733) (by decide +kernel)

theorem noFibPrimeAt1801 : ¬ (Nat.fib 1801).Prime := by
  have hcheck : fermatReject (Nat.fastFib 1801) 1801 (Nat.fastFib 1801) 2 1 = true := by decide +kernel
  intro hp
  exact nonprimeOfFermatReject 1801 hcheck (by rwa [Nat.fastFib_eq])

theorem noFibPrimeAt1811 : ¬ (Nat.fib 1811).Prime :=
  fibCompositeOfFastFibDivisor (n:=1811) (d:=13209433) (by decide +kernel)

def primeIndexRange06 : List ℕ := [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811]

/-- All Fibonacci values in the interval 1697..1822 are composite. -/
theorem noFibPrimeRangeGroup06 {n : ℕ} (hnlo : 1697 ≤ n) (hnhi : n ≤ 1822) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange06 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange06]
  simp only [primeIndexRange06, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1697 hp
  · exact noFibPrimeAt1699 hp
  · exact noFibPrimeAt1709 hp
  · exact noFibPrimeAt1721 hp
  · exact noFibPrimeAt1723 hp
  · exact noFibPrimeAt1733 hp
  · exact noFibPrimeAt1741 hp
  · exact noFibPrimeAt1747 hp
  · exact noFibPrimeAt1753 hp
  · exact noFibPrimeAt1759 hp
  · exact noFibPrimeAt1777 hp
  · exact noFibPrimeAt1783 hp
  · exact noFibPrimeAt1787 hp
  · exact noFibPrimeAt1789 hp
  · exact noFibPrimeAt1801 hp
  · exact noFibPrimeAt1811 hp

end MathGacha
