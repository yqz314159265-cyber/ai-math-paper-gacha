import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group03

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows03 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock03.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows03Check :
    primePowerExtensionRows03.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage03 :
    ∀ j : Fin 120, (3329 + j.val).Coprime (Nat.factorial 68) →
      3329 + j.val ∈ primePowerExtensionRows03.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock03 {p : ℕ}
    (hlo : 3329 ≤ p) (hhi : p ≤ 3448)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 120 := ⟨p - 3329, by omega⟩
  have heq : 3329 + j.val = p := by dsimp [j]; omega
  have hcop' : (3329 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows03.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage03 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows03Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
