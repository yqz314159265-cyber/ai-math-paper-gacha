import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic

namespace MathGacha

theorem fib_mod_eight_period (n : ℕ) :
    Nat.fib (n + 12) % 8 = Nat.fib n % 8 ∧
    Nat.fib (n + 13) % 8 = Nat.fib (n + 1) % 8 := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
      · have hrec1 : Nat.fib (n + 14) = Nat.fib (n + 12) + Nat.fib (n + 13) := by
          convert (Nat.fib_add_two (n := n + 12)) using 1
        have hrec2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
        calc
          Nat.fib (n + 14) % 8 = (Nat.fib (n + 12) + Nat.fib (n + 13)) % 8 := by rw [hrec1]
          _ = (Nat.fib n + Nat.fib (n + 1)) % 8 := by
            rw [Nat.add_mod (Nat.fib (n + 12)) (Nat.fib (n + 13)) 8,
              Nat.add_mod (Nat.fib n) (Nat.fib (n + 1)) 8, ih.1, ih.2]
          _ = Nat.fib (n + 2) % 8 := by rw [← hrec2]

theorem fib_mod_eight_five (k : ℕ) : Nat.fib (12 * k + 5) % 8 = 5 := by
  induction k with
  | zero => norm_num [Nat.fib]
  | succ k ih =>
      have h := (fib_mod_eight_period (12 * k + 5)).1
      have heq : 12 * (k + 1) + 5 = (12 * k + 5) + 12 := by omega
      rw [heq, h, ih]

theorem fib_mod_eight_seven (k : ℕ) : Nat.fib (12 * k + 7) % 8 = 5 := by
  induction k with
  | zero => norm_num [Nat.fib]
  | succ k ih =>
      have h := (fib_mod_eight_period (12 * k + 7)).1
      have heq : 12 * (k + 1) + 7 = (12 * k + 7) + 12 := by omega
      rw [heq, h, ih]

theorem not_isSquare_fib_mod_eight_five (n : ℕ)
    (h : Nat.fib n % 8 = 5) : ¬ IsSquare (Nat.fib n) := by
  rintro ⟨a, ha⟩
  have hm := congrArg (fun x : ℕ => x % 8) ha
  rw [Nat.mul_mod] at hm
  have hr : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases r : a % 8 <;> norm_num [r] at hm <;> omega

theorem fib_prime_index_nonsquare_of_mod_twelve (p : ℕ) (_hp : p.Prime)
    (hclass : p % 12 = 5 ∨ p % 12 = 7) : ¬ IsSquare (Nat.fib p) := by
  rcases hclass with h5 | h7
  · have heq : p = 12 * (p / 12) + 5 := by omega
    rw [heq]
    exact not_isSquare_fib_mod_eight_five _ (fib_mod_eight_five _)
  · have heq : p = 12 * (p / 12) + 7 := by omega
    rw [heq]
    exact not_isSquare_fib_mod_eight_five _ (fib_mod_eight_seven _)

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

theorem lucas_mod_four_period (n : ℕ) :
    lucas (n + 12) % 4 = lucas n % 4 ∧
    lucas (n + 13) % 4 = lucas (n + 1) % 4 := by
  induction n with
  | zero => norm_num [lucas]
  | succ n ih =>
      constructor
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2
      · calc
          lucas (n + 14) % 4 = (lucas (n + 12) + lucas (n + 13)) % 4 := by
            rw [show n + 14 = (n + 12) + 2 by omega, lucas]
          _ = (lucas n + lucas (n + 1)) % 4 := by
            rw [Nat.add_mod (lucas (n + 12)) (lucas (n + 13)) 4,
              Nat.add_mod (lucas n) (lucas (n + 1)) 4, ih.1, ih.2]
          _ = lucas (n + 2) % 4 := by
            rw [show n + 2 = n + 2 by rfl, lucas]

theorem lucas_mod_four_shift (t k : ℕ) : lucas (12 * t + k) % 4 = lucas k % 4 := by
  induction t with
  | zero => simp
  | succ t iht =>
      have h := (lucas_mod_four_period (12 * t + k)).1
      have heq : 12 * (t + 1) + k = (12 * t + k) + 12 := by omega
      rw [heq, h, iht]

theorem lucas_mod_four_of_even_not_three (k : ℕ) (hk2 : k % 2 = 0)
    (hk3 : k % 3 ≠ 0) : lucas k % 4 = 3 := by
  have hmod : k % 12 ∈ ({2, 4, 8, 10} : Finset ℕ) := by
    have hklt : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
    interval_cases r : k % 12 <;> norm_num at hk2 hk3 ⊢ <;> omega
  have heq : k = 12 * (k / 12) + k % 12 := (Nat.div_add_mod k 12).symm
  have hcases := Finset.mem_insert.mp hmod
  rcases hcases with h | h
  · rw [heq, h, lucas_mod_four_shift]
    norm_num [lucas]
  · rcases Finset.mem_insert.mp h with h | h
    · rw [heq, h, lucas_mod_four_shift]
      norm_num [lucas]
    · rcases Finset.mem_insert.mp h with h | h
      · rw [heq, h, lucas_mod_four_shift]
        norm_num [lucas]
      · simp only [Finset.mem_singleton] at h
        rw [heq, h, lucas_mod_four_shift]
        norm_num [lucas]

theorem fib_lucas_antiperiod (k : ℕ) (hkeven : k % 2 = 0) (m : ℤ) :
    Int.fib (m + 2 * (k : ℤ)) + Int.fib m =
      (Int.fib ((k : ℤ) - 1) + Int.fib ((k : ℤ) + 1)) * Int.fib (m + k) := by
  have hneg : Int.fib (-(k : ℤ)) = -Int.fib k := by
    rw [Int.fib_neg]
    have hkEven : Even k := Nat.even_iff.mpr hkeven
    have hkEvenInt : Even (k : ℤ) := (Int.even_coe_nat k).2 hkEven
    simp [hkEvenInt]
  have hneg' : Int.fib (-(k : ℤ) - 1) = Int.fib (k + 1) := by
    have hidx : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, Int.fib_neg_natCast]
    have hkpow : Even (k + 2) := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hkeven
      refine ⟨q + 1, ?_⟩
      omega
    rw [Even.neg_one_pow hkpow, one_mul]
    have hnat : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_num
    rw [← hnat, Int.fib_natCast]
  have h1 := Int.fib_add (k : ℤ) (m + k)
  have h2 := Int.fib_add (-(k : ℤ)) (m + k)
  rw [hneg, hneg'] at h2
  have hi1 : (k : ℤ) + (m + k) = m + 2 * (k : ℤ) := by ring
  have hi2 : -(k : ℤ) + (m + k) = m := by ring
  rw [hi1] at h1
  rw [hi2] at h2
  rw [h1, h2]
  ring

end MathGacha
