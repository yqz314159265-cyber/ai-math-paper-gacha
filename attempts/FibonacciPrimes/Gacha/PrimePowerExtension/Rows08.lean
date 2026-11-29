import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group08

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows08 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock08.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows08Check :
    primePowerExtensionRows08.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage08 :
    ∀ j : Fin 92, (3851 + j.val).Coprime (Nat.factorial 68) →
      3851 + j.val ∈ primePowerExtensionRows08.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock08 {p : ℕ}
    (hlo : 3851 ≤ p) (hhi : p ≤ 3942)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 92 := ⟨p - 3851, by omega⟩
  have heq : 3851 + j.val = p := by dsimp [j]; omega
  have hcop' : (3851 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows08.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage08 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows08Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
