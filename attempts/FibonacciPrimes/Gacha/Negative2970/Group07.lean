import Gacha.Negative2970.Group00

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem noFibPrimeAt1823 : ¬ (Nat.fib 1823).Prime :=
  fibCompositeOfFastFibDivisor (n:=1823) (d:=83857) (by decide +kernel)

theorem noFibPrimeAt1831 : ¬ (Nat.fib 1831).Prime :=
  fibCompositeOfFastFibDivisor (n:=1831) (d:=98873) (by decide +kernel)

theorem noFibPrimeAt1847 : ¬ (Nat.fib 1847).Prime :=
  fibCompositeOfFastFibDivisor (n:=1847) (d:=210557) (by decide +kernel)

theorem noFibPrimeAt1861 : ¬ (Nat.fib 1861).Prime :=
  fibCompositeOfFastFibDivisor (n:=1861) (d:=266941977317457911569) (by decide +kernel)

theorem noFibPrimeAt1867 : ¬ (Nat.fib 1867).Prime :=
  fibCompositeOfFastFibDivisor (n:=1867) (d:=3733) (by decide +kernel)

theorem noFibPrimeAt1871 : ¬ (Nat.fib 1871).Prime :=
  fibCompositeOfFastFibDivisor (n:=1871) (d:=295272078293) (by decide +kernel)

theorem noFibPrimeAt1873 : ¬ (Nat.fib 1873).Prime :=
  fibCompositeOfFastFibDivisor (n:=1873) (d:=983105875629276913) (by decide +kernel)

theorem noFibPrimeAt1877 : ¬ (Nat.fib 1877).Prime :=
  fibCompositeOfFastFibDivisor (n:=1877) (d:=16721026558358821) (by decide +kernel)

theorem noFibPrimeAt1879 : ¬ (Nat.fib 1879).Prime :=
  fibCompositeOfFastFibDivisor (n:=1879) (d:=22549) (by decide +kernel)

theorem noFibPrimeAt1889 : ¬ (Nat.fib 1889).Prime :=
  fibCompositeOfFastFibDivisor (n:=1889) (d:=117487016927244645982960577) (by decide +kernel)

theorem noFibPrimeAt1901 : ¬ (Nat.fib 1901).Prime :=
  fibCompositeOfFastFibDivisor (n:=1901) (d:=6027424661) (by decide +kernel)

theorem noFibPrimeAt1907 : ¬ (Nat.fib 1907).Prime :=
  fibCompositeOfFastFibDivisor (n:=1907) (d:=72902608153833070067269) (by decide +kernel)

theorem noFibPrimeAt1913 : ¬ (Nat.fib 1913).Prime :=
  fibCompositeOfFastFibDivisor (n:=1913) (d:=38261) (by decide +kernel)

theorem noFibPrimeAt1931 : ¬ (Nat.fib 1931).Prime :=
  fibCompositeOfFastFibDivisor (n:=1931) (d:=903709) (by decide +kernel)

theorem noFibPrimeAt1933 : ¬ (Nat.fib 1933).Prime :=
  fibCompositeOfFastFibDivisor (n:=1933) (d:=307188493) (by decide +kernel)

theorem noFibPrimeAt1949 : ¬ (Nat.fib 1949).Prime :=
  fibCompositeOfFastFibDivisor (n:=1949) (d:=180775607040585341) (by decide +kernel)

def primeIndexRange07 : List ℕ := [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949]

/-- All Fibonacci values in the interval 1823..1950 are composite. -/
theorem noFibPrimeRangeGroup07 {n : ℕ} (hnlo : 1823 ≤ n) (hnhi : n ≤ 1950) : ¬ (Nat.fib n).Prime := by
  intro hp
  have hidx := (fib_prime_index_prime_or_four hp).resolve_right (by omega)
  have hmem : n ∈ primeIndexRange07 := by
    interval_cases n
    all_goals
      norm_num [Nat.Prime] at hidx
      all_goals norm_num [primeIndexRange07]
  simp only [primeIndexRange07, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noFibPrimeAt1823 hp
  · exact noFibPrimeAt1831 hp
  · exact noFibPrimeAt1847 hp
  · exact noFibPrimeAt1861 hp
  · exact noFibPrimeAt1867 hp
  · exact noFibPrimeAt1871 hp
  · exact noFibPrimeAt1873 hp
  · exact noFibPrimeAt1877 hp
  · exact noFibPrimeAt1879 hp
  · exact noFibPrimeAt1889 hp
  · exact noFibPrimeAt1901 hp
  · exact noFibPrimeAt1907 hp
  · exact noFibPrimeAt1913 hp
  · exact noFibPrimeAt1931 hp
  · exact noFibPrimeAt1933 hp
  · exact noFibPrimeAt1949 hp

end MathGacha
