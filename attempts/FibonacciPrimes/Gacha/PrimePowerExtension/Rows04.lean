import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group04

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows04 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock04.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows04Check :
    primePowerExtensionRows04.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage04 :
    ∀ j : Fin 90, (3449 + j.val).Coprime (Nat.factorial 68) →
      3449 + j.val ∈ primePowerExtensionRows04.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock04 {p : ℕ}
    (hlo : 3449 ≤ p) (hhi : p ≤ 3538)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 90 := ⟨p - 3449, by omega⟩
  have heq : 3449 + j.val = p := by dsimp [j]; omega
  have hcop' : (3449 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows04.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage04 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows04Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
