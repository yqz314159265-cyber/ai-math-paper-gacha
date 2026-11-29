import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group02

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows02 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock02.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows02Check :
    primePowerExtensionRows02.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage02 :
    ∀ j : Fin 108, (3221 + j.val).Coprime (Nat.factorial 68) →
      3221 + j.val ∈ primePowerExtensionRows02.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock02 {p : ℕ}
    (hlo : 3221 ≤ p) (hhi : p ≤ 3328)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 108 := ⟨p - 3221, by omega⟩
  have heq : 3221 + j.val = p := by dsimp [j]; omega
  have hcop' : (3221 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows02.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage02 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows02Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
