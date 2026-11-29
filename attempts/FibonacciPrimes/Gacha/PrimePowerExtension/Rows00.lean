import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group00

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows00 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock00.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows00Check :
    primePowerExtensionRows00.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage00 :
    ∀ j : Fin 137, (2972 + j.val).Coprime (Nat.factorial 68) →
      2972 + j.val ∈ primePowerExtensionRows00.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock00 {p : ℕ}
    (hlo : 2972 ≤ p) (hhi : p ≤ 3108)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 137 := ⟨p - 2972, by omega⟩
  have heq : 2972 + j.val = p := by dsimp [j]; omega
  have hcop' : (2972 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows00.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage00 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows00Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
