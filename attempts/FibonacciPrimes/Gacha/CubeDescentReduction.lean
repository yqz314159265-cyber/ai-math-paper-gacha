import Gacha.CubeDescentCases

namespace MathGacha

/-! The variables `A`, `B`, and `C` are the integer coordinates in
`α = (A + B∛10 + C∛100)/3`, and `X = 5z²` is the positive abscissa from
Lagarias–Weisser's Fibonacci reduction. The two predicates below retain the
same unit sign in every coefficient equation. -/

def cubeCaseOneUnitRepresentation (A B C X : ℤ) : Prop :=
  2 * A * B + 10 * C ^ 2 = 0 ∧
    ((B ^ 2 + 2 * A * C = -9 ∧ 9 * X = A ^ 2 + 20 * B * C) ∨
     (B ^ 2 + 2 * A * C = 9 ∧ 9 * X = -(A ^ 2 + 20 * B * C)))

def cubeCaseTwoUnitRepresentation (A B C X : ℤ) : Prop :=
  ((27 * X = 23 * A ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 +
      100 * A * B + 220 * A * C + 460 * B * C ∧
    11 * A ^ 2 + 50 * B ^ 2 + 230 * C ^ 2 + 46 * A * B +
      100 * A * C + 220 * B * C = 0 ∧
    5 * A ^ 2 + 23 * B ^ 2 + 110 * C ^ 2 + 22 * A * B +
      46 * A * C + 100 * B * C = -27) ∨
   (27 * X = -(23 * A ^ 2 + 110 * B ^ 2 + 500 * C ^ 2 +
      100 * A * B + 220 * A * C + 460 * B * C) ∧
    11 * A ^ 2 + 50 * B ^ 2 + 230 * C ^ 2 + 46 * A * B +
      100 * A * C + 220 * B * C = 0 ∧
    5 * A ^ 2 + 23 * B ^ 2 + 110 * C ^ 2 + 22 * A * B +
      46 * A * C + 100 * B * C = 27))

/-- If a positive odd `z` gives `X = 5z²` and the coefficients satisfy one
of the two sign-coupled unit representations, then `z = 1`. The first unit
case uses the finite coefficient classification; the second forces `X` even,
contrary to `5z²` with odd `z`. -/
theorem cube_descent_representation_forces_odd_root_one
    (z A B C X : ℤ) (hzpos : 0 < z) (hzodd : Odd z)
    (hX : X = 5 * z ^ 2)
    (hrep : cubeCaseOneUnitRepresentation A B C X ∨
      cubeCaseTwoUnitRepresentation A B C X) : z = 1 := by
  have hXpos : 0 < X := by rw [hX]; positivity
  rcases hrep with hcaseOne | hcaseTwo
  · rcases hcaseOne with ⟨h₀, hsign⟩
    rcases hsign with ⟨hs, hXrel⟩ | ⟨hs, hXrel⟩
    · have hClass := cube_case_one_classification A B C h₀ (Or.inr hs)
      have hXfive := cube_case_one_positive_X A B C X hClass
        (Or.inr ⟨hs, hXrel⟩) hXpos
      nlinarith [hX, hXfive, hzpos, sq_nonneg (z - 1)]
    · have hClass := cube_case_one_classification A B C h₀ (Or.inl hs)
      have hXfive := cube_case_one_positive_X A B C X hClass
        (Or.inl ⟨hs, hXrel⟩) hXpos
      nlinarith [hX, hXfive, hzpos, sq_nonneg (z - 1)]
  · rcases hcaseTwo with hplus | hminus
    · have hEvenX := cube_case_two_X_even A B C X (Or.inl hplus.1) hplus.2.1
      rcases hzodd with ⟨k, hk⟩
      have hOddX : Odd X := by
        refine ⟨10 * k ^ 2 + 10 * k + 2, ?_⟩
        rw [hX, hk]
        ring
      rcases hEvenX with ⟨m, hm⟩
      rcases hOddX with ⟨q, hq⟩
      omega
    · have hEvenX := cube_case_two_X_even A B C X (Or.inr hminus.1) hminus.2.1
      rcases hzodd with ⟨k, hk⟩
      have hOddX : Odd X := by
        refine ⟨10 * k ^ 2 + 10 * k + 2, ?_⟩
        rw [hX, hk]
        ring
      rcases hEvenX with ⟨m, hm⟩
      rcases hOddX with ⟨q, hq⟩
      omega

end MathGacha
