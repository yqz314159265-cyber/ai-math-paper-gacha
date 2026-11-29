import PrimeGapExact

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace OeisA92243Exact

private theorem counts_261150_valid : exactCountsCheck 21 1833291 (PrimeGapBitmask.compMask 957 0 5 21) 10 956 77 261150 126043 126043 = true := by decide +kernel

theorem score_at_261150 : OeisA92243.a 261150 = 1 := by
  apply exact_score_of_check 21 1833291
    (PrimeGapBitmask.compMask 957 0 5 21) 10 956 77 261150
    126043 126043
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro k hk
    exact (PrimeGapBitmask.testBit_compMask_sound 957 0 5 21 k
      (by decide) (by decide) hk).2
  · decide
  · exact counts_261150_valid

end OeisA92243Exact
