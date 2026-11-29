import PrimeGapTug

/-! Exact integer scores extending the prime-gap bitmask certificate of wiseguy325. -/

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace OeisA92243Exact

def upCount (E B smComp dep kMax D : ℕ) : ℕ :=
  PrimeGapBitmask.swarPopcount E
    (PrimeGapBitmask.gapGo
      (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) D 1
      (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) 0 0 0 0).2.1

def downCount (E B smComp dep kMax D : ℕ) : ℕ :=
  PrimeGapBitmask.swarPopcount E
    (PrimeGapBitmask.gapGo
      (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) D 1
      (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) 0 0 0 0).2.2

theorem a_value_of_bitmask_counts
    (E B smComp dep kMax D n up down : ℕ)
    (hB_ge2 : 2 ≤ B) (hB_lt22 : B < 2 ^ 22) (hBE : B ≤ 2 ^ E)
    (hn_ge2 : 2 ≤ n) (hkMax_len : kMax ≤ 2 ^ dep)
    (hbound : 2 * B ≤ (2 * kMax + 3) ^ 2)
    (hsm_sound : ∀ k, smComp.testBit k = true → ¬ Nat.Prime (2 * k + 1))
    (hcheck : PrimeGapBitmask.tugOfWarCheck E B smComp dep kMax D n = true)
    (hup : upCount E B smComp dep kMax D = up)
    (hdown : downCount E B smComp dep kMax D = down) :
    OeisA92243.a n = 1 + (up : ℤ) - down := by
  unfold OeisA92243.a OeisA92243.primeGap
  rw [if_neg (by omega : ¬ n ≤ 1)]
  have hscore := PrimeGapBitmask.primeGapTugOfWar_score_eq_of_bitmask
    E B smComp dep kMax D n hB_ge2 hB_lt22 hBE hn_ge2 hkMax_len hbound
    hsm_sound hcheck
  have hup' : PrimeGapBitmask.swarPopcount E
      (PrimeGapBitmask.gapGo
        (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) D 1
        (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) 0 0 0 0).2.1 = up := by
    simpa [upCount] using hup
  have hdown' : PrimeGapBitmask.swarPopcount E
      (PrimeGapBitmask.gapGo
        (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) D 1
        (PrimeGapBitmask.oddPrimeMask B smComp dep kMax) 0 0 0 0).2.2 = down := by
    simpa [downCount] using hdown
  rw [hup', hdown'] at hscore
  exact hscore

def exactCountsCheck (E B smComp dep kMax D n up down : ℕ) : Bool :=
  let P := PrimeGapBitmask.oddPrimeMask B smComp dep kMax
  let r := PrimeGapBitmask.gapGo P D 1 P 0 0 0 0
  (r.1 == (1 <<< (B - 1))) && (PrimeGapBitmask.swarPopcount E P == n) &&
    (PrimeGapBitmask.swarPopcount E r.2.1 == up) &&
    (PrimeGapBitmask.swarPopcount E r.2.2 == down)

theorem exact_score_of_check
    (E B smComp dep kMax D n up down : ℕ)
    (hB_ge2 : 2 ≤ B) (hB_lt22 : B < 2 ^ 22) (hBE : B ≤ 2 ^ E)
    (hn_ge2 : 2 ≤ n) (hkMax_len : kMax ≤ 2 ^ dep)
    (hbound : 2 * B ≤ (2 * kMax + 3) ^ 2)
    (hs : ∀ k, smComp.testBit k = true → ¬ Nat.Prime (2 * k + 1))
    (hle : down ≤ up)
    (h : exactCountsCheck E B smComp dep kMax D n up down = true) :
    OeisA92243.a n = 1 + (up : ℤ) - down := by
  simp only [exactCountsCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, hn⟩, hu⟩, hd⟩ := h
  apply a_value_of_bitmask_counts E B smComp dep kMax D n up down
    hB_ge2 hB_lt22 hBE hn_ge2 hkMax_len hbound hs _ hu hd
  simp only [PrimeGapBitmask.tugOfWarCheck, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  exact ⟨⟨hr, hn⟩, by rw [hu, hd]; exact hle⟩

end OeisA92243Exact
