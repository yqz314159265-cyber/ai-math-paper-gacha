import PrimeGapExact

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace OeisA92243Exact

private theorem counts_500000_valid : exactCountsCheck 22 3684396 (PrimeGapBitmask.compMask 1357 0 5 25) 11 1356 79 500000 241836 241320 = true := by decide +kernel

theorem score_at_500000 : OeisA92243.a 500000 = 517 := by
  apply exact_score_of_check 22 3684396
    (PrimeGapBitmask.compMask 1357 0 5 25) 11 1356 79 500000
    241836 241320
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro k hk
    exact (PrimeGapBitmask.testBit_compMask_sound 1357 0 5 25 k
      (by decide) (by decide) hk).2
  · decide
  · exact counts_500000_valid

end OeisA92243Exact
