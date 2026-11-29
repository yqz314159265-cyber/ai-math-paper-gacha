import Gacha.OddFibSquares
import Gacha.MangoldtPowers
import Mathlib.Tactic

open ArithmeticFunction

namespace MathGacha

theorem fib_mod_seven_period (n : ℕ) :
    Nat.fib (n + 16) % 7 = Nat.fib n % 7 ∧
    Nat.fib (n + 17) % 7 = Nat.fib (n + 1) % 7 := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
      · have hrec1 : Nat.fib (n + 18) = Nat.fib (n + 16) + Nat.fib (n + 17) := by
          convert (Nat.fib_add_two (n := n + 16)) using 1
        have hrec2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
        calc
          Nat.fib (n + 18) % 7 = (Nat.fib (n + 16) + Nat.fib (n + 17)) % 7 := by rw [hrec1]
          _ = (Nat.fib n + Nat.fib (n + 1)) % 7 := by
            rw [Nat.add_mod (Nat.fib (n + 16)) (Nat.fib (n + 17)) 7,
              Nat.add_mod (Nat.fib n) (Nat.fib (n + 1)) 7, ih.1, ih.2]
          _ = Nat.fib (n + 2) % 7 := by rw [← hrec2]

theorem fib_mod_seven_shift (t r : ℕ) :
    Nat.fib (16 * t + r) % 7 = Nat.fib r % 7 := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h := (fib_mod_seven_period (16 * t + r)).1
      have heq : 16 * (t + 1) + r = (16 * t + r) + 16 := by omega
      rw [heq, h, ih]

theorem fib_mod_seven_of_mod_eight_three (n : ℕ) (h : n % 8 = 3) :
    Nat.fib n % 7 = 2 ∨ Nat.fib n % 7 = 5 := by
  have hclass : n % 16 = 3 ∨ n % 16 = 11 := by
    have hn : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    interval_cases r : n % 16 <;> norm_num at h ⊢ <;> omega
  have hdecomp : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  rcases hclass with hr | hr
  · rw [hdecomp, hr, fib_mod_seven_shift]
    norm_num [Nat.fib]
  · rw [hdecomp, hr, fib_mod_seven_shift]
    norm_num [Nat.fib]

theorem fib_mod_seven_of_mod_eight_five (n : ℕ) (h : n % 8 = 5) :
    Nat.fib n % 7 = 2 ∨ Nat.fib n % 7 = 5 := by
  have hclass : n % 16 = 5 ∨ n % 16 = 13 := by
    have hn : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    interval_cases r : n % 16 <;> norm_num at h ⊢ <;> omega
  have hdecomp : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
  rcases hclass with hr | hr
  · rw [hdecomp, hr, fib_mod_seven_shift]
    norm_num [Nat.fib]
  · rw [hdecomp, hr, fib_mod_seven_shift]
    norm_num [Nat.fib]

theorem not_cube_of_mod_seven_two_or_five {n : ℕ}
    (h : n % 7 = 2 ∨ n % 7 = 5) : ¬ ∃ a : ℕ, n = a ^ 3 := by
  rintro ⟨a, rfl⟩
  have ha : a % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases r : a % 7 <;> norm_num [Nat.pow_mod, r] at h

theorem fib_not_cube_of_mod_eight_three_or_five (n : ℕ)
    (h : n % 8 = 3 ∨ n % 8 = 5) : ¬ ∃ a : ℕ, Nat.fib n = a ^ 3 := by
  rcases h with h3 | h5
  · exact not_cube_of_mod_seven_two_or_five (fib_mod_seven_of_mod_eight_three n h3)
  · exact not_cube_of_mod_seven_two_or_five (fib_mod_seven_of_mod_eight_five n h5)

theorem nonsquare_noncube_primeIffFiveMangoldt {n : ℕ} (hn : 1 < n)
    (hs : ¬ IsSquare n) (hc : ¬ ∃ a : ℕ, n = a ^ 3) :
    n.Prime ↔ Real.log n < 5 * vonMangoldt n := by
  have h := mangoldtThresholdIffBoundedPrimePower hn 4
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, show (4 : ℝ) + 1 = 5 by norm_num] at h
  constructor
  · intro hp
    exact h.mpr ⟨n, 1, hp, by decide, by decide, by simp⟩
  · intro H
    obtain ⟨q, e, hq, hpos, hbound, hpow⟩ := h.mp H
    have hcases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [← hpow]
      simpa using hq
    · exact (hs ⟨q, by simpa [pow_two] using hpow.symm⟩).elim
    · exact (hc ⟨q, hpow.symm⟩).elim
    · apply (hs ⟨q ^ 2, ?_⟩).elim
      calc
        n = q ^ 4 := hpow.symm
        _ = (q ^ 2) * (q ^ 2) := by ring

theorem primeIndexFiveMangoldt {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hclass : p % 8 = 3 ∨ p % 8 = 5) :
    (Nat.fib p).Prime ↔ Real.log (Nat.fib p) < 5 * vonMangoldt (Nat.fib p) := by
  have hg := Nat.le_fib_self (show 5 ≤ p by omega)
  exact nonsquare_noncube_primeIffFiveMangoldt (by omega)
    (oddIndexFibNotSquare p (hp.odd_of_ne_two (by omega)) (by omega))
    (fib_not_cube_of_mod_eight_three_or_five p hclass)

theorem primeIndexResidueMangoldt {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    (Nat.fib p).Prime ↔
      Real.log (Nat.fib p) <
        (if p % 8 = 3 ∨ p % 8 = 5 then (5 : ℝ) else 3) * vonMangoldt (Nat.fib p) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod2 : (p % 8) % 2 = 1 := by
    calc
      (p % 8) % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)
      _ = 1 := hpmod2
  have hres : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have hlt : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hres with h1 | h3 | hclass5 | h7
  · have h := primeIndexTripleMangoldt hp h5
    simpa [h1] using h
  · have h := primeIndexFiveMangoldt hp h5 (Or.inl h3)
    simpa [h3] using h
  · have h := primeIndexFiveMangoldt hp h5 (Or.inr hclass5)
    simpa [hclass5] using h
  · have h := primeIndexTripleMangoldt hp h5
    simpa [h7] using h

theorem originalIffResidueMangoldt :
    Original ↔ ∀ B : ℕ, ∃ p > max B 5, p.Prime ∧
      Real.log (Nat.fib p) <
        (if p % 8 = 3 ∨ p % 8 = 5 then (5 : ℝ) else 3) * vonMangoldt (Nat.fib p) := by
  rw [originalIffUnboundedPrimeIndices]
  constructor
  · intro h B
    obtain ⟨p, hpB, hp, hprime⟩ := h (max B 5)
    exact ⟨p, hpB, hp, (primeIndexResidueMangoldt hp (by omega)).mp hprime⟩
  · intro h B
    obtain ⟨p, hpB, hp, hm⟩ := h B
    exact ⟨p, by omega, hp, (primeIndexResidueMangoldt hp (by omega)).mpr hm⟩

end MathGacha
