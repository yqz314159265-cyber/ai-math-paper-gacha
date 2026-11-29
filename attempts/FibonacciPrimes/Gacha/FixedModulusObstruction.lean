import Gacha.Period
import Gacha.OddFibSquares
import Gacha.CompositePowerOdd
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

/-- Equality of both initial coordinates propagates through the recurrence. -/
theorem fibState_periodic_of_return (m T n : ℕ) (hT : fibState m T = fibState m 0) :
    fibState m (n + T) = fibState m n := by
  induction n with
  | zero => simpa using hT
  | succ n ih =>
    rw [show n.succ + T = (n+T)+1 by omega, fibState_succ, ih]
    exact (fibState_succ m n).symm

theorem fibState_periodic_mul (m T n k : ℕ) (hT : fibState m T = fibState m 0) :
    fibState m (n + k * T) = fibState m n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, fibState_periodic_of_return m T (n+k*T) hT, ih]

theorem fib_one_of_period_class {m T n : ℕ} (hn : 1 ≤ n)
    (hT : fibState m T = fibState m 0) (hclass : n ≡ 1 [MOD T]) :
    Nat.fib n ≡ 1 [MOD m] := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hn).mp hclass.symm
  have hidx : 1 + k*T = n := by rw [Nat.mul_comm k T, ← hk]; omega
  have hs := congrArg Prod.fst (fibState_periodic_mul m T 1 k hT)
  rw [hidx] at hs
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [fibState] using hs

/-- At arbitrarily large prime indices, every fixed modulus can see the
square residue one even though the actual Fibonacci number is nonsquare.
The square of the same index also gives residue one, with a Fibonacci
value that is not a prime power. -/
theorem exists_large_prime_index_fib_one_mod_nonsquare (M B : ℕ) (hM : 2≤M) :
    ∃ p : ℕ, B<p ∧ 5<p ∧ p.Prime ∧ Nat.fib p ≡ 1 [MOD M] ∧
      ¬IsSquare (Nat.fib p) ∧ Nat.fib (p^2) ≡ 1 [MOD M] ∧ ¬IsPrimePow (Nat.fib (p^2)) := by
  obtain ⟨i,j,hij,_,hcoll⟩ := fibState_collision M hM
  let T := j-i
  have ht : 0<T := Nat.sub_pos_of_lt hij
  have hT : fibState M T = fibState M 0 := (fibState_collision_returns M i j hij hcoll).symm
  obtain ⟨p,hp,hbound,hmod⟩ := Nat.exists_prime_gt_modEq_one (max B 5) ht.ne'
  have h5 : 5<p := lt_of_le_of_lt (le_max_right _ _) hbound
  have ho := hp.odd_of_ne_two (by omega)
  have h2 : 6<p^2 := by nlinarith
  have hmod2 : p^2 ≡ 1 [MOD T] := by simpa using hmod.pow 2
  have hcomp : ¬Nat.Prime (p^2) := by simpa only [pow_two] using Nat.not_prime_mul hp.ne_one hp.ne_one
  exact ⟨p,lt_of_le_of_lt (le_max_left _ _) hbound,h5,hp,fib_one_of_period_class hp.pos hT hmod,
    oddIndexFibNotSquare p ho (by omega),fib_one_of_period_class (by omega) hT hmod2,
    oddCompositeFibNotPrimePow h2 (by simpa only [pow_two] using ho.mul ho) hcomp⟩

/-- The same pair passes the residue-one test for every positive modulus
up to an arbitrarily prescribed bound. -/
theorem exists_simultaneous_residue_one_obstruction (K B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬IsSquare (Nat.fib p) ∧ ¬IsPrimePow (Nat.fib (p^2)) ∧
      ∀ m, 0<m → m≤K → Nat.fib p ≡ 1 [MOD m] ∧ Nat.fib (p^2) ≡ 1 [MOD m] := by
  have hlarge : 2≤2*K.factorial := by have := Nat.factorial_pos K; omega
  obtain ⟨p,hpB,_,hp,hfirst,hsq,hsecond,hnp⟩ :=
    exists_large_prime_index_fib_one_mod_nonsquare (2*K.factorial) B hlarge
  refine ⟨p,hpB,hp,hsq,hnp,?_⟩
  intro m hm hmK
  have hmD : m ∣ 2*K.factorial := (Nat.dvd_factorial hm hmK).trans (dvd_mul_left _ _)
  exact ⟨hfirst.of_dvd hmD,hsecond.of_dvd hmD⟩

end MathGacha
