import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group07

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows07 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock07.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows07Check :
    primePowerExtensionRows07.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage07 :
    ∀ j : Fin 118, (3733 + j.val).Coprime (Nat.factorial 68) →
      3733 + j.val ∈ primePowerExtensionRows07.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock07 {p : ℕ}
    (hlo : 3733 ≤ p) (hhi : p ≤ 3850)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 118 := ⟨p - 3733, by omega⟩
  have heq : 3733 + j.val = p := by dsimp [j]; omega
  have hcop' : (3733 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows07.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage07 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows07Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
