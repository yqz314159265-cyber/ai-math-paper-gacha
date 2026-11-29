import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group05

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows05 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock05.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows05Check :
    primePowerExtensionRows05.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage05 :
    ∀ j : Fin 92, (3539 + j.val).Coprime (Nat.factorial 68) →
      3539 + j.val ∈ primePowerExtensionRows05.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock05 {p : ℕ}
    (hlo : 3539 ≤ p) (hhi : p ≤ 3630)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 92 := ⟨p - 3539, by omega⟩
  have heq : 3539 + j.val = p := by dsimp [j]; omega
  have hcop' : (3539 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows05.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage05 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows05Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
