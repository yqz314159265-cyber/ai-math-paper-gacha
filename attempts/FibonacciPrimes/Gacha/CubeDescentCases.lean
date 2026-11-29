import Mathlib.Tactic

namespace MathGacha

/-- The first coefficient equation forces the square relation's numerator
to be divisible by `405`. -/
theorem cube_case_one_B_dvd_405 (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = 9 ∨ B ^ 2 + 2 * A * C = -9) :
    B ∣ 405 := by
  have hC : 5 * C ^ 2 = -A * B := by nlinarith [h₁]
  have hsq : (B ^ 2 + 2 * A * C) ^ 2 = 81 := by
    rcases h₂ with h | h <;> rw [h] <;> norm_num
  have hid : 5 * (B ^ 2 + 2 * A * C) ^ 2 =
      B * (5 * B ^ 3 + 20 * A * B * C - 4 * A ^ 3) := by
    calc
      5 * (B ^ 2 + 2 * A * C) ^ 2 =
          5 * B ^ 4 + 20 * A * B ^ 2 * C + 4 * A ^ 2 * (5 * C ^ 2) := by ring
      _ = 5 * B ^ 4 + 20 * A * B ^ 2 * C - 4 * A ^ 3 * B := by rw [hC]; ring
      _ = B * (5 * B ^ 3 + 20 * A * B * C - 4 * A ^ 3) := by ring
  refine ⟨5 * B ^ 3 + 20 * A * B * C - 4 * A ^ 3, ?_⟩
  calc
    405 = 5 * 81 := by norm_num
    _ = 5 * (B ^ 2 + 2 * A * C) ^ 2 := by rw [hsq]
    _ = B * (5 * B ^ 3 + 20 * A * B * C - 4 * A ^ 3) := hid

/-- Eliminating `A` gives the cubic relation recorded in the descent. -/
theorem cube_case_one_cube_identity (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0) :
    10 * C ^ 3 = B * (B ^ 2 - (B ^ 2 + 2 * A * C)) := by
  have hmul := congrArg (fun z : ℤ => z * C) h₁
  nlinarith [hmul]

/-- The zero-coefficient case cannot satisfy the second coefficient
equation. -/
theorem cube_case_one_B_ne_zero (A C : ℤ)
    (h₁ : 2 * A * (0:ℤ) + 10 * C ^ 2 = 0)
    (h₂ : (0:ℤ) ^ 2 + 2 * A * C = 9 ∨ (0:ℤ) ^ 2 + 2 * A * C = -9) :
    False := by
  have hC : C = 0 := by norm_num at h₁; nlinarith [sq_nonneg C]
  rcases h₂ with h | h <;> rw [hC] at h <;> norm_num at h

/-- The divisibility certificate gives the announced absolute bound. -/
theorem cube_case_one_B_abs_le_405 (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = 9 ∨ B ^ 2 + 2 * A * C = -9) :
    |B| ≤ 405 := by
  have hdiv := cube_case_one_B_dvd_405 A B C h₁ h₂
  have habsdiv : |B| ∣ (405:ℤ) := (abs_dvd B 405).2 hdiv
  exact Int.le_of_dvd (by norm_num) habsdiv

/-- A coarse but explicit bound on the remaining cube coefficient, sufficient
for finite checking. -/
theorem cube_case_one_C_abs_lt_200 (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = 9 ∨ B ^ 2 + 2 * A * C = -9) :
    |C| < 200 := by
  have hBabs := cube_case_one_B_abs_le_405 A B C h₁ h₂
  have hB : -405 ≤ B ∧ B ≤ 405 := abs_le.mp hBabs
  have hBsq : B ^ 2 ≤ 405 ^ 2 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 405 - B by omega)
      (show (0:ℤ) ≤ 405 + B by omega)]
  have hD : |B ^ 2 - (B ^ 2 + 2 * A * C)| ≤ 164034 := by
    rcases h₂ with h | h
    · rw [h]
      apply abs_le.mpr
      constructor <;> nlinarith [hBsq]
    · rw [h]
      apply abs_le.mpr
      constructor <;> nlinarith [hBsq]
  have hCubic := cube_case_one_cube_identity A B C h₁
  have hR : |B * (B ^ 2 - (B ^ 2 + 2 * A * C))| ≤ 66433770 := by
    rw [abs_mul]
    calc
      |B| * |B ^ 2 - (B ^ 2 + 2 * A * C)| ≤ 405 * 164034 :=
        mul_le_mul hBabs hD (abs_nonneg _) (by norm_num)
      _ = 66433770 := by norm_num
  have hEqAbs := congrArg abs hCubic
  have hEq : 10 * |C| ^ 3 = |B * (B ^ 2 - (B ^ 2 + 2 * A * C))| := by
    simpa [abs_mul, abs_pow] using hEqAbs
  by_contra hc
  have hlarge : (200:ℤ) ≤ |C| := by omega
  have hpow : (200:ℤ) ^ 3 ≤ |C| ^ 3 := by gcongr
  have hlargeR : (80000000:ℤ) ≤
      |B * (B ^ 2 - (B ^ 2 + 2 * A * C))| := by nlinarith [hEq, hpow]
  nlinarith [hR]

/-- A second elimination identity gives an exact cube for `A` once `B` and
the sign are fixed. -/
theorem cube_case_one_A_cube_identity (A B C s : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = s) :
    4 * A ^ 3 * B = -5 * (s - B ^ 2) ^ 2 := by
  have hAB : A * B = -5 * C ^ 2 := by nlinarith [h₁]
  have hAC : 2 * A * C = s - B ^ 2 := by linarith
  calc
    4 * A ^ 3 * B = 4 * A ^ 2 * (A * B) := by ring
    _ = 4 * A ^ 2 * (-5 * C ^ 2) := by rw [hAB]
    _ = -5 * (2 * A * C) ^ 2 := by ring
    _ = -5 * (s - B ^ 2) ^ 2 := by rw [hAC]

/-- The divisor bound reduces the possible nonzero values of `B` to the
twenty signed divisors of 405. -/
theorem cube_case_one_B_choices (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = 9 ∨ B ^ 2 + 2 * A * C = -9) :
    B = -405 ∨ B = -135 ∨ B = -81 ∨ B = -45 ∨ B = -27 ∨ B = -15 ∨
    B = -9 ∨ B = -5 ∨ B = -3 ∨ B = -1 ∨ B = 1 ∨ B = 3 ∨ B = 5 ∨
    B = 9 ∨ B = 15 ∨ B = 27 ∨ B = 45 ∨ B = 81 ∨ B = 135 ∨ B = 405 := by
  have hdiv := cube_case_one_B_dvd_405 A B C h₁ h₂
  have hBabs := cube_case_one_B_abs_le_405 A B C h₁ h₂
  have hb := abs_le.mp hBabs
  rcases hb with ⟨hlo, hhi⟩
  interval_cases B <;> norm_num at hdiv <;> norm_num

/-- No integer cube lies strictly between consecutive cubes. This is the
order-theoretic step used by the finite coefficient certificate. -/
theorem cube_case_one_no_cube_between (A c x : ℤ)
    (hlo : c ^ 3 < x) (hhi : x < (c + 1) ^ 3) (hA : A ^ 3 = x) : False := by
  have hc : StrictMono (fun z : ℤ => z ^ 3) :=
    (by decide : Odd (3:ℕ)).strictMono_pow
  by_cases hca : c < A
  · have hca' : c + 1 ≤ A := by omega
    have hlt := hc.monotone hca'
    change (c + 1) ^ 3 ≤ A ^ 3 at hlt
    rw [hA] at hlt
    omega
  · have hac : A ≤ c := by omega
    have hle := hc.monotone hac
    change A ^ 3 ≤ c ^ 3 at hle
    rw [hA] at hle
    omega

/-- Exact integer-coefficient classification. The only cube cases in the
twenty signed divisors are certified by equality; every other quotient
lies strictly between adjacent integer cubes. -/
theorem cube_case_one_classification (A B C : ℤ)
    (h₁ : 2 * A * B + 10 * C ^ 2 = 0)
    (h₂ : B ^ 2 + 2 * A * C = 9 ∨ B ^ 2 + 2 * A * C = -9) :
    (A = -5 ∧ B = 1 ∧ C = 1) ∨
    (A = 5 ∧ B = -1 ∧ C = -1) ∨
    (A = -4 ∧ B = 5 ∧ C = 2) ∨
    (A = 4 ∧ B = -5 ∧ C = -2) ∨
    (A = 0 ∧ B = 3 ∧ C = 0) ∨
    (A = 0 ∧ B = -3 ∧ C = 0) := by
  have hBs := cube_case_one_B_choices A B C h₁ h₂
  rcases hBs with hB1 | hB2 | hB3 | hB4 | hB5 | hB6 | hB7 | hB8 | hB9 | hB10 | hB11 | hB12 | hB13 | hB14 | hB15 | hB16 | hB17 | hB18 | hB19 | hB20
  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-405:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 83028544 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 436) (x := 83028544)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-405:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 83046769 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 436) (x := 83046769)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-135:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 3072432 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 145) (x := 3072432)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-135:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 3078507 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 145) (x := 3078507)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-81:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 662480 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 87) (x := 662480)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-81:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 666125 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 87) (x := 666125)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-45:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 112896 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 48) (x := 112896)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-45:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 114921 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 48) (x := 114921)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-27:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 24000 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 28) (x := 24000)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-27:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 25215 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 29) (x := 25215)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-15:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 3888 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 15) (x := 3888)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-15:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 4563 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 16) (x := 4563)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-9:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 720 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 8) (x := 720)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-9:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 1125 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 10) (x := 1125)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-5:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 64 := by nlinarith [hF]
      have hA : A = 4 := by
        apply (Odd.pow_injective (R := ℤ) (by decide : Odd (3:ℕ)))
        norm_num [hA3]
      have hC : C = -2 := by
        rw [hA] at hs
        norm_num at hs
        omega
      simp [hA, hC]

    · have hF := cube_case_one_A_cube_identity A (-5:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 289 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 6) (x := 289)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-3:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA : A = 0 := hF
      have hC : C = 0 := by
        rw [hA] at h₁
        norm_num at h₁
        nlinarith [sq_nonneg C]
      simp [hA, hC]

    · have hF := cube_case_one_A_cube_identity A (-3:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 135 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 5) (x := 135)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (-1:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 80 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := 4) (x := 80)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (-1:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = 125 := by nlinarith [hF]
      have hA : A = 5 := by
        apply (Odd.pow_injective (R := ℤ) (by decide : Odd (3:ℕ)))
        norm_num [hA3]
      have hC : C = -1 := by
        rw [hA] at hs
        norm_num at hs
        omega
      simp [hA, hC]

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (1:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -80 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -5) (x := -80)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (1:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -125 := by nlinarith [hF]
      have hA : A = -5 := by
        apply (Odd.pow_injective (R := ℤ) (by decide : Odd (3:ℕ)))
        norm_num [hA3]
      have hC : C = 1 := by
        rw [hA] at hs
        norm_num at hs
        omega
      simp [hA, hC]

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (3:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA : A = 0 := hF
      have hC : C = 0 := by
        rw [hA] at h₁
        norm_num at h₁
        nlinarith [sq_nonneg C]
      simp [hA, hC]

    · have hF := cube_case_one_A_cube_identity A (3:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -135 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -6) (x := -135)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (5:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -64 := by nlinarith [hF]
      have hA : A = -4 := by
        apply (Odd.pow_injective (R := ℤ) (by decide : Odd (3:ℕ)))
        norm_num [hA3]
      have hC : C = 2 := by
        rw [hA] at hs
        norm_num at hs
        omega
      simp [hA, hC]

    · have hF := cube_case_one_A_cube_identity A (5:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -289 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -7) (x := -289)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (9:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -720 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -9) (x := -720)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (9:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -1125 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -11) (x := -1125)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (15:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -3888 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -16) (x := -3888)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (15:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -4563 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -17) (x := -4563)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (27:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -24000 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -29) (x := -24000)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (27:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -25215 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -30) (x := -25215)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (45:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -112896 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -49) (x := -112896)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (45:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -114921 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -49) (x := -114921)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (81:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -662480 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -88) (x := -662480)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (81:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -666125 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -88) (x := -666125)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (135:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -3072432 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -146) (x := -3072432)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (135:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -3078507 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -146) (x := -3078507)
        (by norm_num) (by norm_num) hA3)

  · subst B
    rcases h₂ with hs | hs
    · have hF := cube_case_one_A_cube_identity A (405:ℤ) C (9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -83028544 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -437) (x := -83028544)
        (by norm_num) (by norm_num) hA3)

    · have hF := cube_case_one_A_cube_identity A (405:ℤ) C (-9:ℤ) h₁ hs
      norm_num at hF
      have hA3 : A ^ 3 = -83046769 := by nlinarith [hF]
      exact False.elim (cube_case_one_no_cube_between (A := A) (c := -437) (x := -83046769)
        (by norm_num) (by norm_num) hA3)


/-- All six candidates in the classification satisfy the signed coefficient equations. -/
theorem cube_case_one_classification_iff (A B C : ℤ) :
    (2*A*B+10*C^2=0 ∧ (B^2+2*A*C=9 ∨ B^2+2*A*C= -9)) ↔
      ((A = -5 ∧ B = 1 ∧ C = 1) ∨ (A = 5 ∧ B = -1 ∧ C = -1) ∨
       (A = -4 ∧ B = 5 ∧ C = 2) ∨ (A = 4 ∧ B = -5 ∧ C = -2) ∨
       (A = 0 ∧ B = 3 ∧ C = 0) ∨ (A = 0 ∧ B = -3 ∧ C = 0)) := by
  constructor
  · rintro ⟨h1,h2⟩
    exact cube_case_one_classification A B C h1 h2
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num

/-- The positivity filter on the six coefficient triples leaves the original
positive solution `X = 5`. -/
theorem cube_case_one_positive_X (A B C X : ℤ)
    (hClass :
      (A = -5 ∧ B = 1 ∧ C = 1) ∨
      (A = 5 ∧ B = -1 ∧ C = -1) ∨
      (A = -4 ∧ B = 5 ∧ C = 2) ∨
      (A = 4 ∧ B = -5 ∧ C = -2) ∨
      (A = 0 ∧ B = 3 ∧ C = 0) ∨
      (A = 0 ∧ B = -3 ∧ C = 0))
    (hXrel :
      (B ^ 2 + 2 * A * C = 9 ∧ 9 * X = -(A ^ 2 + 20 * B * C)) ∨
      (B ^ 2 + 2 * A * C = -9 ∧ 9 * X = A ^ 2 + 20 * B * C))
    (hXpos : 0 < X) : X = 5 := by
  rcases hClass with h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases hXrel with h | h
    all_goals norm_num at hXpos h
    all_goals omega

/-- The coefficient expansion for
`(A² + 20BC, 2AB + 10C², B² + 2AC) (23 + 11θ + 5θ²)` in the basis
`1, θ, θ²`, with `θ³ = 10`. Both input triples come from numerators with
denominator 3, so their product has denominator 27. -/
theorem cube_case_two_coefficient_expansion (A B C : ℤ) :
    23 * (A ^ 2 + 20 * B * C) + 50 * (2 * A * B + 10 * C ^ 2) +
        110 * (B ^ 2 + 2 * A * C) =
          23 * A ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 + 100 * A * B +
            220 * A * C + 460 * B * C ∧
    11 * (A ^ 2 + 20 * B * C) + 23 * (2 * A * B + 10 * C ^ 2) +
        50 * (B ^ 2 + 2 * A * C) =
          11 * A ^ 2 + 50 * B ^ 2 + 230 * C ^ 2 + 46 * A * B +
            100 * A * C + 220 * B * C ∧
    5 * (A ^ 2 + 20 * B * C) + 11 * (2 * A * B + 10 * C ^ 2) +
        23 * (B ^ 2 + 2 * A * C) =
          5 * A ^ 2 + 23 * B ^ 2 + 110 * C ^ 2 + 22 * A * B +
            46 * A * C + 100 * B * C := by
  exact ⟨by ring, by ring, by ring⟩

/-- In the second unit case, the displayed quadratic coefficient equations
force `A` and hence `X` to be even. -/
theorem cube_case_two_X_even (A B C X : ℤ)
    (h₁ : 27 * X = 23 * A ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 +
      100 * A * B + 220 * A * C + 460 * B * C ∨
      27 * X = -(23 * A ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 +
      100 * A * B + 220 * A * C + 460 * B * C))
    (h₂ : 11 * A ^ 2 + 50 * B ^ 2 + 230 * C ^ 2 + 46 * A * B +
      100 * A * C + 220 * B * C = 0) : Even X := by
  have hA : Even A := by
    rcases A.even_or_odd with he | ho
    · exact he
    · rcases ho with ⟨a, rfl⟩
      have h2 := h₂
      ring_nf at h2
      omega
  rcases hA with ⟨a, rfl⟩
  have hP : Even (23 * (2 * a) ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 +
      100 * (2 * a) * B + 220 * (2 * a) * C + 460 * B * C) := by
    refine ⟨46 * a ^ 2 + 55 * B ^ 2 + 250 * C ^ 2 + 100 * a * B +
      220 * a * C + 230 * B * C, ?_⟩
    ring
  rcases hP with ⟨p, hp⟩
  rcases h₁ with h | h
  · refine ⟨X / 2, ?_⟩
    ring_nf at hp h
    omega
  · refine ⟨X / 2, ?_⟩
    ring_nf at hp h
    omega

end MathGacha
