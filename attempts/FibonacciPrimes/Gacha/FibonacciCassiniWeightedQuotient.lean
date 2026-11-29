/-
Research round 2 was prospectively opened before this file was created; its
opening record is `state/research/rounds/round-0002-dc54613b3979f40b.json`.
The first-order `primeFactorsList` weighted identity imported below predates
that opening. This file adds the integer lift and Cassini quotient consequence.
-/
import Gacha.FibonacciFlagshipWeightedFactors
import Gacha.PrimeIndexCassiniQuotient
import Gacha.DicksonSieve
import Mathlib.Tactic

namespace MathGacha

abbrev primeIndexInert (p : ℕ) : Prop := p % 5 = 2 ∨ p % 5 = 3

/-- The prime-index Fibonacci sign, written as an integer for the Cassini lift. -/
def primeIndexFibonacciSign (p : ℕ) : ℤ :=
  if primeIndexInert p then -1 else 1

/-- The neighboring Fibonacci index selected by the quadratic character. -/
abbrev primeIndexNeighborIndex := neighborIndex

/-- Integer version of the signed factor data.  Its second coordinate is
`(q-ε_q)/p`, and so the sum below is an ordinary signed integer sum. -/
def fibFactorSignedIntData (p q : ℕ) : ℤ × ℤ :=
  (if p ∣ q + 1 then -1 else 1,
    (((if p ∣ q + 1 then (q + 1) / p else (q - 1) / p) : ℕ) : ℤ))

/-- Signed multiplier sum over the actual complete prime-factor list of F_p;
`List.map` and `List.sum` preserve repeated factors. -/
def fibFactorWeightedIntSum (p : ℕ) : ℤ :=
  ((Nat.fib p).primeFactorsList.map
    (fun q => (fibFactorSignedIntData p q).1 * (fibFactorSignedIntData p q).2)).sum

/-- Casting the integer sum to `ZMod (p^2)` recovers the sum in the factor-list
identity. -/
theorem fibFactorWeightedIntSum_cast {p : ℕ} :
    (fibFactorWeightedIntSum p : ZMod (p ^ 2)) = fibFactorWeightedSum p := by
  unfold fibFactorWeightedIntSum fibFactorWeightedSum fibFactorSignedDataList
  rw [Int.cast_list_sum]
  apply congrArg List.sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro q hq
  by_cases hneg : p ∣ q + 1
  · simp only [Function.comp_apply, fibFactorSignedIntData,
      fibFactorSignedData, if_pos hneg, Int.cast_mul, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
  · simp only [Function.comp_apply, fibFactorSignedIntData,
      fibFactorSignedData, if_neg hneg, Int.cast_mul, Int.cast_one,
      Int.cast_natCast]

/-- The branch-sign product from the complete factor list equals the
quadratic-character sign selected by the residue of p modulo 5. -/
theorem fibFactorSignProduct_eq_indexSign {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    fibFactorSignProduct p = (primeIndexFibonacciSign p : ZMod (p ^ 2)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpar := negativeFibFactorCountParity hp hp5
  by_cases hi : primeIndexInert p
  · have hn : negativeFibFactorCount p % 2 = 1 := by
      exact hpar.mpr (by simpa [primeIndexInert] using hi)
    have hdecomp : negativeFibFactorCount p =
        2 * (negativeFibFactorCount p / 2) + 1 := by omega
    rw [fibFactorSignProduct_eq_negativeCount, hdecomp]
    simp [primeIndexFibonacciSign, hi, pow_add, pow_mul]
  · have hn : negativeFibFactorCount p % 2 ≠ 1 := by
      intro h
      exact hi (by simpa [primeIndexInert] using hpar.mp h)
    have hdecomp : negativeFibFactorCount p =
        2 * (negativeFibFactorCount p / 2) := by omega
    rw [fibFactorSignProduct_eq_negativeCount, hdecomp]
    simp [primeIndexFibonacciSign, hi, pow_mul]

/-- Algebraic Cassini step: if `F-s-s*p*W` vanishes modulo p² and Cassini's
lift holds, the neighboring Fibonacci value equals `2*p*W` modulo p². -/
theorem weightedCassini_neighborRemainder {p s F m W : ℤ}
    (hs : s ^ 2 = 1)
    (hfirst : p ^ 2 ∣ F - s - s * p * W)
    (hcassini : p ^ 2 ∣ 2 * s * (F - s) - m) :
    p ^ 2 ∣ 2 * p * W - m := by
  obtain ⟨a, ha⟩ := hfirst
  obtain ⟨b, hb⟩ := hcassini
  refine ⟨b - 2 * s * a, ?_⟩
  calc
    2 * p * W - m = 2 * s ^ 2 * p * W - m := by simp [hs]
    _ = (2 * s * (F - s) - m) - (2 * s) * (F - s - s * p * W) := by ring
    _ = p ^ 2 * b - (2 * s) * (p ^ 2 * a) := by rw [hb, ha]
    _ = p ^ 2 * (b - 2 * s * a) := by ring

/-- The weighted prime-factor sum determines the neighboring Fibonacci
quotient modulo p.  Specifically, if epsilon is the quadratic-character sign
of five and `S = Σ ε_q (q-ε_q)/p` over `F_p.primeFactorsList`, then
`F_(p-epsilon)/p = 2S (mod p)`. -/
theorem fibPrimeIndexNeighborQuotient_eq_twiceWeightedSum {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    ((Nat.fib (primeIndexNeighborIndex p) / p : ℕ) : ZMod p) =
      (2 : ZMod p) * (fibFactorWeightedIntSum p : ZMod p) := by
  let s : ℤ := primeIndexFibonacciSign p
  let W : ℤ := fibFactorWeightedIntSum p
  let m : ℤ := Nat.fib (primeIndexNeighborIndex p)
  have hs : s ^ 2 = 1 := by
    dsimp [s, primeIndexFibonacciSign, primeIndexInert]
    split_ifs <;> norm_num
  have hweighted : (Nat.fib p : ZMod (p ^ 2)) =
      (s : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * (W : ZMod (p ^ 2))) := by
    have h := fibPrimeFactorsList_weightedIdentity hp hp5
    rw [fibFactorSignProduct_eq_indexSign hp hp5,
      ← fibFactorWeightedIntSum_cast] at h
    simpa [s, W] using h
  have hfirst : (p : ℤ) ^ 2 ∣ (Nat.fib p : ℤ) - s - s * p * W := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [hweighted]
    ring
  have hCassini : (p : ℤ) ^ 2 ∣
      2 * s * ((Nat.fib p : ℤ) - s) - m := by
    simpa [s, m, primeIndexFibonacciSign, primeIndexNeighborIndex, neighborIndex,
      primeIndexInert] using primeIndexCassiniQuotient hp hp5
  have hneighborDvd : p ∣ Nat.fib (primeIndexNeighborIndex p) := by
    simpa [primeIndexNeighborIndex, neighborIndex, primeIndexInert] using
      primeDvdNeighborFib hp hp5
  have hrem : (p : ℤ) ^ 2 ∣ 2 * (p : ℤ) * W - m :=
    weightedCassini_neighborRemainder hs hfirst hCassini
  obtain ⟨a, ha⟩ := hrem
  let t : ℤ := (Nat.fib (primeIndexNeighborIndex p) / p : ℕ)
  have hm : m = (p : ℤ) * t := by
    dsimp [m, t]
    have hnat := Nat.mul_div_cancel' hneighborDvd
    exact_mod_cast hnat.symm
  have hrem' : 2 * (p : ℤ) * W - (p : ℤ) * t =
      (p : ℤ) ^ 2 * a := by
    simpa [hm] using ha
  have hcancel : (p : ℤ) * (2 * W - t) = (p : ℤ) * ((p : ℤ) * a) := by
    calc
      (p : ℤ) * (2 * W - t) = 2 * (p : ℤ) * W - (p : ℤ) * t := by ring
      _ = (p : ℤ) ^ 2 * a := hrem'
      _ = (p : ℤ) * ((p : ℤ) * a) := by ring
  have hpInt : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiff : (p : ℤ) ∣ t - 2 * W := by
    refine ⟨-a, ?_⟩
    have hc := mul_left_cancel₀ hpInt hcancel
    calc
      t - 2 * W = -(2 * W - t) := by ring
      _ = -((p : ℤ) * a) := by rw [hc]
      _ = (p : ℤ) * (-a) := by ring
  have hz : ((t - 2 * W : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiff
  have hzCast : (t : ZMod p) - 2 * (W : ZMod p) = 0 := by
    simpa [Int.cast_sub, Int.cast_mul, t] using hz
  have heq : (t : ZMod p) = 2 * (W : ZMod p) := sub_eq_zero.mp hzCast
  calc
    ((Nat.fib (primeIndexNeighborIndex p) / p : ℕ) : ZMod p) =
        (t : ZMod p) := by simp only [t, Int.cast_natCast]
    _ = 2 * (W : ZMod p) := heq

/-- Since p divides the selected neighbor already, it has a repeated p-factor
exactly when the integer weighted sum vanishes modulo p. This is the exact
square-divisibility criterion supplied by the new quotient identity. -/
theorem fibPrimeIndexNeighborSquareDivisibility_iff_weightedSum_zero
    {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    p ^ 2 ∣ Nat.fib (primeIndexNeighborIndex p) ↔
      (fibFactorWeightedIntSum p : ZMod p) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hNeighborDvd : p ∣ Nat.fib (primeIndexNeighborIndex p) := by
    simpa [primeIndexNeighborIndex, neighborIndex, primeIndexInert] using
      primeDvdNeighborFib hp hp5
  have hquot := fibPrimeIndexNeighborQuotient_eq_twiceWeightedSum hp hp5
  have hmulDiv : Nat.fib (primeIndexNeighborIndex p) =
      p * (Nat.fib (primeIndexNeighborIndex p) / p) :=
    (Nat.mul_div_cancel' hNeighborDvd).symm
  have hdivSquare :
      p ^ 2 ∣ Nat.fib (primeIndexNeighborIndex p) ↔
        p ∣ Nat.fib (primeIndexNeighborIndex p) / p := by
    constructor
    · intro hsq
      have hmul : p * p ∣ p * (Nat.fib (primeIndexNeighborIndex p) / p) := by
        rw [← hmulDiv, ← pow_two]
        exact hsq
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
    · intro hquot
      have hmul := Nat.mul_dvd_mul_left p hquot
      rw [hmulDiv, pow_two]
      exact hmul
  have hcastDiv :
      (p ∣ Nat.fib (primeIndexNeighborIndex p) / p) ↔
        ((Nat.fib (primeIndexNeighborIndex p) / p : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff
      (Nat.fib (primeIndexNeighborIndex p) / p) p).symm
  have htwoNe : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hpLe : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hzero :
      ((Nat.fib (primeIndexNeighborIndex p) / p : ℕ) : ZMod p) = 0 ↔
        (fibFactorWeightedIntSum p : ZMod p) = 0 := by
    rw [hquot]
    constructor
    · intro hz
      rcases (mul_eq_zero.mp hz) with htwo | hW
      · exact False.elim (htwoNe htwo)
      · exact hW
    · intro hW
      rw [hW]
      simp
  exact hdivSquare.trans (hcastDiv.trans hzero)

end MathGacha
