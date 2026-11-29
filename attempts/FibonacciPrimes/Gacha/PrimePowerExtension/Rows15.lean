import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group15

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows15 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock15.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows15Check :
    primePowerExtensionRows15.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage15 :
    ∀ j : Fin 86, (4637 + j.val).Coprime (Nat.factorial 68) →
      4637 + j.val ∈ primePowerExtensionRows15.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock15 {p : ℕ}
    (hlo : 4637 ≤ p) (hhi : p ≤ 4722)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 86 := ⟨p - 4637, by omega⟩
  have heq : 4637 + j.val = p := by dsimp [j]; omega
  have hcop' : (4637 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows15.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage15 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows15Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
