/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PrimeGapBitmask

/-! The kernel certificate was contributed by wiseguy325 in Formal Conjectures PR 8626,
commit 54267a25f086f90cd2202cc123ed10397c0a0428. -/

namespace OeisA92243

noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

noncomputable def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

theorem positive_at_261150 : a 261150 > 0 := by
  unfold a primeGap
  rw [if_neg (by decide)]
  exact PrimeGapBitmask.primeGapTugOfWar_pos_of_bitmask 21 1833291
    (PrimeGapBitmask.compMask 957 0 5 21) 10 956 77 261150
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun k hk =>
      (PrimeGapBitmask.testBit_compMask_sound 957 0 5 21 k (by decide) (by decide) hk).2)
    (by rfl)

theorem conjecture1 : ∃ n > 250000, a n > 0 := by
  exact ⟨261150, by decide, positive_at_261150⟩

end OeisA92243
