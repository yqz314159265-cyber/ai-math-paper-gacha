import Gacha.PrimePowerPrefix

namespace MathGacha

/-- Convert a negative Fibonacci row into a prime-power exclusion row.
A zero divisor field denotes the base-two Fermat test with trivial gcd. -/
def primePowerExtensionRowOfPair (row : ℕ × ℕ) : PrimePowerPrefixRow :=
  if row.2 = 0 then .fermat row.1 2 1 else .divisor row.1 row.2

@[simp] theorem primePowerExtensionRowOfPair_index (row : ℕ × ℕ) :
    primePowerPrefixIndex (primePowerExtensionRowOfPair row) = row.1 := by
  rcases row with ⟨p,d⟩
  by_cases h : d = 0 <;> simp [primePowerExtensionRowOfPair, primePowerPrefixIndex, h]

end MathGacha
