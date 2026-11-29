import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group14

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows14 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock14.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows14Check :
    primePowerExtensionRows14.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage14 :
    ∀ j : Fin 124, (4513 + j.val).Coprime (Nat.factorial 68) →
      4513 + j.val ∈ primePowerExtensionRows14.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock14 {p : ℕ}
    (hlo : 4513 ≤ p) (hhi : p ≤ 4636)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 124 := ⟨p - 4513, by omega⟩
  have heq : 4513 + j.val = p := by dsimp [j]; omega
  have hcop' : (4513 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows14.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage14 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows14Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
