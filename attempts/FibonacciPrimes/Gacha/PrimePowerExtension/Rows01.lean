import Gacha.PrimePowerExtension.RowsBase
import Gacha.Negative4722.Group01

namespace MathGacha

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

def primePowerExtensionRows01 : List PrimePowerPrefixRow :=
  fib4722NegativeBlock01.map primePowerExtensionRowOfPair

theorem primePowerExtensionRows01Check :
    primePowerExtensionRows01.all primePowerPrefixRowCheck = true := by
  decide +kernel

theorem primePowerExtensionCoverage01 :
    ∀ j : Fin 112, (3109 + j.val).Coprime (Nat.factorial 68) →
      3109 + j.val ∈ primePowerExtensionRows01.map primePowerPrefixIndex := by
  decide +kernel

theorem noPrimePowerExtensionBlock01 {p : ℕ}
    (hlo : 3109 ≤ p) (hhi : p ≤ 3220)
    (hcop : p.Coprime (Nat.factorial 68)) :
    ¬ IsPrimePow (Nat.fib p) := by
  let j : Fin 112 := ⟨p - 3109, by omega⟩
  have heq : 3109 + j.val = p := by dsimp [j]; omega
  have hcop' : (3109 + j.val).Coprime (Nat.factorial 68) := by
    rw [heq]
    exact hcop
  have hmem : p ∈ primePowerExtensionRows01.map primePowerPrefixIndex := by
    have h := primePowerExtensionCoverage01 j hcop'
    rw [heq] at h
    exact h
  obtain ⟨row, hrow, hidx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerExtensionRows01Check) row hrow
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [hidx] using hbad

end MathGacha
