import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group06

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows06 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock06.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows06Check :
    primePowerExtensionRows06.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage06 :
    ∀ j : Fin 102, (3631 + j.val).Coprime (Nat.factorial 68) →
      3631 + j.val ∈ primePowerExtensionRows06.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock06 {p : ℕ}
    (hlo : 3631 ≤ p) (hhi : p ≤ 3732)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 102 := ⟨p - 3631, by omega⟩
  have heq : 3631 + j.val = p := by dsimp [j]; omega
  have hcop' : (3631 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows06.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage06 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows06Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
