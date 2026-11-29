import Gacha.EighthBoundaryPowerTest
import Gacha.IndexResidue
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MathGacha

/-- A root of the Fibonacci polynomial gives a square root of its discriminant 5. -/
theorem fibRoot_implies_fiveSplit {q : ℕ} (φ : ZMod q) (hφ : φ ^ 2 = φ + 1) :
    IsSquare (5 : ZMod q) := by
  refine ⟨2 * φ - 1, ?_⟩
  calc
    (5 : ZMod q) = 4 * (φ ^ 2 - φ) + 1 := by rw [hφ]; ring
    _ = (2 * φ - 1) * (2 * φ - 1) := by ring

/-- At q−1=8p, the exact power test is the quartic character −1:
φ is square but not a fourth power. -/
theorem rootPowerNegOne_iff_squareNotFourth {p q : ℕ} (hq : q.Prime)
    (hqp : q = 8 * p + 1) (φ : ZMod q) (hφ : φ ^ 2 = φ + 1) :
    φ ^ (2 * p) = -1 ↔ IsSquare φ ∧ ¬ ∃ x : ZMod q, x ^ 4 = φ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hφ0 : φ ≠ 0 := by
    intro hz
    rw [hz] at hφ
    norm_num at hφ
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcardHalf : q / 2 = 4 * p := by omega
  constructor
  · intro hpow
    have hpow4 : φ ^ (4 * p) = 1 := by
      calc
        φ ^ (4 * p) = φ ^ ((2 * p) * 2) := by congr 1; omega
        _ = (φ ^ (2 * p)) ^ 2 := by rw [pow_mul]
        _ = 1 := by rw [hpow]; norm_num
    have hsquare : IsSquare φ := by
      rw [FiniteField.isSquare_iff hchar hφ0, ZMod.card, hcardHalf]
      exact hpow4
    refine ⟨hsquare, ?_⟩
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro hz
      exact hφ0 (by simpa [hz] using hx.symm)
    have hfermat : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hpowOne : φ ^ (2 * p) = 1 := by
      calc
        φ ^ (2 * p) = (x ^ 4) ^ (2 * p) := by rw [← hx]
        _ = x ^ (4 * (2 * p)) := by rw [← pow_mul]
        _ = x ^ (q - 1) := by congr 1; omega
        _ = 1 := hfermat
    rw [hpowOne] at hpow
    exact (Ring.neg_one_ne_one_of_char_ne_two hchar) hpow.symm
  · rintro ⟨hsquare, hnotFourth⟩
    have hpow4 : φ ^ (4 * p) = 1 := by
      rw [FiniteField.isSquare_iff hchar hφ0, ZMod.card, hcardHalf] at hsquare
      exact hsquare
    have hpowSq : (φ ^ (2 * p)) ^ 2 = 1 := by
      calc
        (φ ^ (2 * p)) ^ 2 = φ ^ ((2 * p) * 2) := by rw [← pow_mul]
        _ = φ ^ (4 * p) := by congr 1; omega
        _ = 1 := hpow4
    have hnotOne : φ ^ (2 * p) ≠ 1 := by
      intro hpowOne
      obtain ⟨y, hy⟩ := hsquare
      have hy0 : y ≠ 0 := by
        intro hz
        exact hφ0 (by simpa [hz] using hy)
      have hpowY : y ^ (4 * p) = 1 := by
        calc
          y ^ (4 * p) = y ^ (2 * (2 * p)) := by congr 1; omega
          _ = (y ^ 2) ^ (2 * p) := by rw [pow_mul]
          _ = φ ^ (2 * p) := by rw [hy, pow_two]
          _ = 1 := hpowOne
      have hySquare : IsSquare y := by
        rw [FiniteField.isSquare_iff hchar hy0, ZMod.card, hcardHalf]
        exact hpowY
      obtain ⟨z, hz⟩ := hySquare
      apply hnotFourth
      refine ⟨z, ?_⟩
      calc
        z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ = (z * z) ^ 2 := by ring
        _ = y ^ 2 := by rw [hz]
        _ = φ := by simpa [pow_two] using hy.symm
    rcases mul_self_eq_one_iff.mp (by simpa [pow_two] using hpowSq) with hone | hneg
    · exact False.elim (hnotOne hone)
    · exact hneg

/-- The existing Fibonacci divisibility test, restated as the square/non-fourth-power test. -/
theorem eighthBoundaryDvd_iff_squareNotFourth {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hqp : q = 8 * p + 1) (φ : ZMod q) (hφ : φ ^ 2 = φ + 1) :
    q ∣ Nat.fib p ↔ IsSquare φ ∧ ¬ ∃ x : ZMod q, x ^ 4 = φ := by
  rw [eighthBoundaryDvdIffPowerTest hp hp5 hq hqp φ hφ]
  exact rootPowerNegOne_iff_squareNotFourth hq hqp φ hφ

/-- The square/non-fourth-power classification is the same for either root
of `X²-X-1`; the previous theorem also works for every chosen root. -/
theorem eighthBoundaryQuarticCharacter_independentOfRoot {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime) (hqp : q = 8 * p + 1)
    (φ ψ : ZMod q) (hφ : φ ^ 2 = φ + 1) (hψ : ψ ^ 2 = ψ + 1) :
    (IsSquare φ ∧ ¬ ∃ x : ZMod q, x ^ 4 = φ) ↔
      (IsSquare ψ ∧ ¬ ∃ x : ZMod q, x ^ 4 = ψ) := by
  constructor
  · intro hφchar
    have hd : q ∣ Nat.fib p :=
      (eighthBoundaryDvd_iff_squareNotFourth hp hp5 hq hqp φ hφ).mpr hφchar
    exact (eighthBoundaryDvd_iff_squareNotFourth hp hp5 hq hqp ψ hψ).mp hd
  · intro hψchar
    have hd : q ∣ Nat.fib p :=
      (eighthBoundaryDvd_iff_squareNotFourth hp hp5 hq hqp ψ hψ).mpr hψchar
    exact (eighthBoundaryDvd_iff_squareNotFourth hp hp5 hq hqp φ hφ).mp hd

/-- The prime 8p+1 edge also forces p=5 (mod 6), q=17 (mod 24). -/
theorem eighthBoundaryPrimeModClass {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hqp : q = 8 * p + 1) : p % 6 = 5 ∧ q % 24 = 17 := by
  have hpmod0 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with hone | heq <;> omega
  have hpmod1 : p % 3 ≠ 1 := by
    intro hz
    have hqmod : q % 3 = 0 := by rw [hqp]; omega
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hqmod
    rcases (Nat.dvd_prime hq).mp hd with hone | heq <;> omega
  have hpmod2 : p % 3 = 2 := by
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  constructor
  · rcases hpOdd with ⟨k, hk⟩
    omega
  · rw [hqp]
    omega

/-- When 5 splits at q and p>5, reciprocity forces p=11 (mod 30). -/
theorem eighthBoundarySplitPrimeModClass {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hqp : q = 8 * p + 1) (hsplit : IsSquare (5 : ZMod q)) :
    p % 30 = 11 ∧ q % 240 = 89 := by
  have hq5 : 5 < q := by omega
  have : Fact q.Prime := ⟨hq⟩
  have hfive0 : (5 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hz
    have hle : q ≤ 5 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hleg : legendreSym q 5 = 1 := by
    have hsplitInt : IsSquare ((5 : ℤ) : ZMod q) := by exact_mod_cast hsplit
    simpa using
      (legendreSym.eq_one_iff (p := q) (a := (5 : ℤ)) (by exact_mod_cast hfive0)).mpr hsplitInt
  have hnotNeg : legendreSym q 5 ≠ -1 := by rw [hleg]; norm_num
  have hqmod01 : q % 5 = 1 ∨ q % 5 = 4 := by
    have hnot23 : ¬ (q % 5 = 2 ∨ q % 5 = 3) := by
      intro hc
      exact hnotNeg ((legendreSym_five_eq_neg_one_iff (q := q) (by omega)).mpr hc)
    have hnot0 : q % 5 ≠ 0 := by
      intro hz
      have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hq).mp hd with hone | heq <;> omega
    have hlt : q % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases h : q % 5 <;> omega
  have hpmod0 : p % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with hone | heq <;> omega
  have hqrel : q % 5 = (8 * (p % 5) + 1) % 5 := by rw [hqp]; omega
  have hpmod1 : p % 5 = 1 := by
    have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hres : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases hres with h1 | h2 | h3 | h4
    · exact h1
    · have hq2 : q % 5 = 2 := by rw [hqrel, h2]
      rcases hqmod01 with h | h <;> omega
    · have hq0 : q % 5 = 0 := by rw [hqrel, h3]
      rcases hqmod01 with h | h <;> omega
    · have hq3 : q % 5 = 3 := by rw [hqrel, h4]
      rcases hqmod01 with h | h <;> omega
  have hmod6 := eighthBoundaryPrimeModClass hp hp5 hq hqp
  constructor <;> omega

end MathGacha
