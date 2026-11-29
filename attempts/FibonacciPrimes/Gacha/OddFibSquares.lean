import Gacha.DyadicOddIndices
import Gacha.FibNonSquare
import Gacha.LucasAntiperiod
import Gacha.MangoldtPowers

open ArithmeticFunction

namespace MathGacha

/-- The Lucas value at a positive index is the sum of the neighboring Fibonacci values. -/
theorem lucasOfSuccessor (n : ℕ) : lucas (n+1) = Nat.fib n + Nat.fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    change lucas ((n+1)+2) = _
    rw [lucas,h₀,h₁]
    have a : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have b : Nat.fib (n+2+2) = Nat.fib (n+2) + Nat.fib (n+1+2) := Nat.fib_add_two
    omega

theorem lucasShiftAtPositiveEven {k : ℕ} (hk : 0<k) (heven : k%2=0) (j : ℤ) :
    (Int.fib (j+2*(k:ℤ)) : ZMod (lucas k)) = -(Int.fib j : ZMod (lucas k)) := by
  have hL : (lucas k:ℤ) = Int.fib ((k:ℤ)-1) + Int.fib ((k:ℤ)+1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have a : (↑(u+1:ℕ):ℤ)-1 = (u:ℤ) := by push_cast; ring
    have b : (↑(u+1:ℕ):ℤ)+1 = (↑(u+2:ℕ):ℤ) := by push_cast; ring
    rw [a,b,Int.fib_natCast,Int.fib_natCast,lucasOfSuccessor,Nat.cast_add]
  have hd : (lucas k:ℤ) ∣ Int.fib (j+2*(k:ℤ)) + Int.fib j := by
    refine ⟨Int.fib (j+k),?_⟩
    rw [hL]
    exact fib_lucas_antiperiod k heven j
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  rw [Int.cast_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Cohn's nonsquare obstruction at every odd positive index greater than one. -/
theorem oddIndexFibNotSquare (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) :
    ¬ IsSquare (Nat.fib n) := by
  obtain ⟨e,t,he,ht,hside⟩ := odd_index_dyadic_neighbor n hn h3
  have hek : e ≠ 0 := by omega
  let k := 2^e
  have hkeven : k % 2 = 0 := by
    cases e with
    | zero => contradiction
    | succ e => simp [k,pow_succ]
  have hk3 : k % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ 2^e := Nat.dvd_of_mod_eq_zero h
    exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hdiv)
  apply nonSquareOfNegOneResidue (lucas_mod_four_of_even_not_three k hkeven hk3)
  apply negOneFibOfAntiperiod (k:=k) ht _ hside
  exact lucasShiftAtPositiveEven (pow_pos (by decide) _) hkeven

/-- Prime values at odd prime indices can be recognized at one third of the
whole-term logarithm, through exclusion of the prime-square alternative. -/
theorem primeIndexTripleMangoldt {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    (Nat.fib p).Prime ↔ Real.log (Nat.fib p) < 3 * vonMangoldt (Nat.fib p) := by
  have hg := Nat.le_fib_self (show 5 ≤ p by omega)
  exact nonsquarePrimeIffTripleMangoldt (by omega)
    (oddIndexFibNotSquare p (hp.odd_of_ne_two (by omega)) (by omega))

theorem originalIffUnboundedTripleMangoldt :
    Original ↔ ∀ B : ℕ, ∃ p > max B 5, p.Prime ∧
      Real.log (Nat.fib p) < 3 * vonMangoldt (Nat.fib p) := by
  rw [originalIffUnboundedPrimeIndices]
  constructor
  · intro h B
    obtain ⟨p,hp,hpr,hf⟩ := h (max B 5)
    exact ⟨p,hp,hpr,(primeIndexTripleMangoldt hpr (by omega)).mp hf⟩
  · intro h B
    obtain ⟨p,hp,hpr,hf⟩ := h B
    exact ⟨p,by omega,hpr,(primeIndexTripleMangoldt hpr (by omega)).mpr hf⟩

end MathGacha
