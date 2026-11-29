import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group13

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows13 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock13.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows13Check :
    primePowerExtensionRows13.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage13 :
    ∀ j : Fin 116, (4397 + j.val).Coprime (Nat.factorial 68) →
      4397 + j.val ∈ primePowerExtensionRows13.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock13 {p : ℕ}
    (hlo : 4397 ≤ p) (hhi : p ≤ 4512)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 116 := ⟨p - 4397, by omega⟩
  have heq : 4397 + j.val = p := by dsimp [j]; omega
  have hcop' : (4397 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows13.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage13 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows13Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
