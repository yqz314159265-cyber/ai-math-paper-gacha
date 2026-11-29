import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group12

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows12 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock12.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows12Check :
    primePowerExtensionRows12.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage12 :
    ∀ j : Fin 126, (4271 + j.val).Coprime (Nat.factorial 68) →
      4271 + j.val ∈ primePowerExtensionRows12.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock12 {p : ℕ}
    (hlo : 4271 ≤ p) (hhi : p ≤ 4396)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 126 := ⟨p - 4271, by omega⟩
  have heq : 4271 + j.val = p := by dsimp [j]; omega
  have hcop' : (4271 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows12.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage12 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows12Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
