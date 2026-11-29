import Gacha.Certified4723
import Gacha.PrimePowerExtension.Rows00
import Gacha.PrimePowerExtension.Rows01
import Gacha.PrimePowerExtension.Rows02
import Gacha.PrimePowerExtension.Rows03
import Gacha.PrimePowerExtension.Rows04
import Gacha.PrimePowerExtension.Rows05
import Gacha.PrimePowerExtension.Rows06
import Gacha.PrimePowerExtension.Rows07
import Gacha.PrimePowerExtension.Rows08
import Gacha.PrimePowerExtension.Rows09
import Gacha.PrimePowerExtension.Rows10
import Gacha.PrimePowerExtension.Rows11
import Gacha.PrimePowerExtension.Rows12
import Gacha.PrimePowerExtension.Rows13
import Gacha.PrimePowerExtension.Rows14
import Gacha.PrimePowerExtension.Rows15

namespace MathGacha

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

def primePowerExtensionRows : List PrimePowerPrefixRow :=
  primePowerExtensionRows00 ++
  primePowerExtensionRows01 ++
  primePowerExtensionRows02 ++
  primePowerExtensionRows03 ++
  primePowerExtensionRows04 ++
  primePowerExtensionRows05 ++
  primePowerExtensionRows06 ++
  primePowerExtensionRows07 ++
  primePowerExtensionRows08 ++
  primePowerExtensionRows09 ++
  primePowerExtensionRows10 ++
  primePowerExtensionRows11 ++
  primePowerExtensionRows12 ++
  primePowerExtensionRows13 ++
  primePowerExtensionRows14 ++
  primePowerExtensionRows15

theorem primePowerExtensionRowsCheck :
    primePowerExtensionRows.all primePowerPrefixRowCheck = true := by
  simp [primePowerExtensionRows, List.all_append, primePowerExtensionRows00Check, primePowerExtensionRows01Check, primePowerExtensionRows02Check, primePowerExtensionRows03Check, primePowerExtensionRows04Check, primePowerExtensionRows05Check, primePowerExtensionRows06Check, primePowerExtensionRows07Check, primePowerExtensionRows08Check, primePowerExtensionRows09Check, primePowerExtensionRows10Check, primePowerExtensionRows11Check, primePowerExtensionRows12Check, primePowerExtensionRows13Check, primePowerExtensionRows14Check, primePowerExtensionRows15Check]


/-- The 207 certified prime indices from 2972 through 4722 are not prime powers. -/
theorem noPrimePowerFrom2972Through4722 {p : ℕ} (hp : p.Prime)
    (hlo : 2972 ≤ p) (hhi : p ≤ 4722) : ¬ IsPrimePow (Nat.fib p) := by
  have hcop : p.Coprime (Nat.factorial 68) := hp.coprime_factorial_of_lt (by omega)
  by_cases h0 : p ≤ 3108
  · exact noPrimePowerExtensionBlock00 (by omega) h0 hcop
  by_cases h1 : p ≤ 3220
  · exact noPrimePowerExtensionBlock01 (by omega) h1 hcop
  by_cases h2 : p ≤ 3328
  · exact noPrimePowerExtensionBlock02 (by omega) h2 hcop
  by_cases h3 : p ≤ 3448
  · exact noPrimePowerExtensionBlock03 (by omega) h3 hcop
  by_cases h4 : p ≤ 3538
  · exact noPrimePowerExtensionBlock04 (by omega) h4 hcop
  by_cases h5 : p ≤ 3630
  · exact noPrimePowerExtensionBlock05 (by omega) h5 hcop
  by_cases h6 : p ≤ 3732
  · exact noPrimePowerExtensionBlock06 (by omega) h6 hcop
  by_cases h7 : p ≤ 3850
  · exact noPrimePowerExtensionBlock07 (by omega) h7 hcop
  by_cases h8 : p ≤ 3942
  · exact noPrimePowerExtensionBlock08 (by omega) h8 hcop
  by_cases h9 : p ≤ 4056
  · exact noPrimePowerExtensionBlock09 (by omega) h9 hcop
  by_cases h10 : p ≤ 4158
  · exact noPrimePowerExtensionBlock10 (by omega) h10 hcop
  by_cases h11 : p ≤ 4270
  · exact noPrimePowerExtensionBlock11 (by omega) h11 hcop
  by_cases h12 : p ≤ 4396
  · exact noPrimePowerExtensionBlock12 (by omega) h12 hcop
  by_cases h13 : p ≤ 4512
  · exact noPrimePowerExtensionBlock13 (by omega) h13 hcop
  by_cases h14 : p ≤ 4636
  · exact noPrimePowerExtensionBlock14 (by omega) h14 hcop
  exact noPrimePowerExtensionBlock15 (by omega) hhi hcop


/-- Exact prime-power support through index 4723. -/
theorem primePowerFibSupportThrough4723 {n : ℕ} (hn : n ≤ 4723) :
    IsPrimePow (Nat.fib n) ↔ n = 6 ∨ n ∈ fibPrimeIndicesThrough4723 := by
  by_cases hsmall : n ≤ 6
  · interval_cases n <;> norm_num [Nat.fib] <;> decide +kernel
  · have hlarge : 6 < n := by omega
    constructor
    · intro hpow
      by_cases hprime : n.Prime
      · by_cases hprevious : n ≤ 2971
        · by_cases hknown : n ∈ fibPrimeIndicesThrough2971
          · exact Or.inr (List.mem_append_left _ hknown)
          · exact ((noPrimePowerAtBadPrimeIndex hprime hprevious hknown) hpow).elim
        · by_cases hlast : n = 4723
          · subst n
            exact Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · have hlo : 2972 ≤ n := by omega
            have hhi : n ≤ 4722 := by omega
            exact ((noPrimePowerFrom2972Through4722 hprime hlo hhi) hpow).elim
      · rcases Nat.even_or_odd n with heven | hodd
        · exact ((evenCompositeFibNotPrimePow hlarge heven) hpow).elim
        · exact ((oddCompositeFibNotPrimePow hlarge hodd hprime) hpow).elim
    · rintro (rfl | hmem)
      · omega
      · exact ((fib_prime_indices_through_4723 n hn).2 hmem).isPrimePow

/-- The 23 prime values and the single proper prime power at index six. -/
theorem card_fib_prime_power_indices_through_4723 :
    ((Finset.range 4724).filter (fun n => IsPrimePow (Nat.fib n))).card = 24 := by
  have hset : ((Finset.range 4724).filter (fun n => IsPrimePow (Nat.fib n))) =
      insert 6 fibPrimeIndicesThrough4723.toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, List.mem_toFinset]
    by_cases h : n ≤ 4723
    · rw [primePowerFibSupportThrough4723 h, and_iff_right (by omega : n < 4724)]
    · have hb : fibPrimeIndicesThrough4723.all (fun k => decide (k ≤ 4723)) = true := by decide +kernel
      have hn : n ∉ fibPrimeIndicesThrough4723 := fun hm =>
        h (of_decide_eq_true ((List.all_eq_true.mp hb) n hm))
      simp [hn, show n ≠ 6 by omega, show ¬ n < 4724 by omega]
  rw [hset]
  decide +kernel

end MathGacha
