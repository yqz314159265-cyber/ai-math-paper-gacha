import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group10

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows10 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock10.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows10Check :
    primePowerExtensionRows10.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage10 :
    ∀ j : Fin 102, (4057 + j.val).Coprime (Nat.factorial 68) →
      4057 + j.val ∈ primePowerExtensionRows10.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock10 {p : ℕ}
    (hlo : 4057 ≤ p) (hhi : p ≤ 4158)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 102 := ⟨p - 4057, by omega⟩
  have heq : 4057 + j.val = p := by dsimp [j]; omega
  have hcop' : (4057 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows10.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage10 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows10Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
