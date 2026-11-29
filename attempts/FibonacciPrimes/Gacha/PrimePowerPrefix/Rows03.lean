import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows03 : List PrimePowerPrefixRow :=
  [.fermat 643 2 1, .fermat 647 2 1, .fermat 653 2 1, .fermat 659 2 1, .fermat 661 2 1, .fermat 673 2 1, .fermat 677 2 1, .fermat 683 2 1, .fermat 691 2 1, .fermat 701 2 1, .fermat 709 2 1, .fermat 719 2 1, .fermat 727 2 1, .fermat 733 2 1, .fermat 739 2 1, .fermat 743 2 1, .fermat 751 2 1, .fermat 757 2 1, .fermat 761 2 36529, .fermat 769 2 1, .fermat 773 2 1, .fermat 787 2 1, .fermat 797 2 1, .fermat 809 2 1, .fermat 811 2 1, .fermat 821 2 1, .fermat 823 2 1, .fermat 827 2 1, .fermat 829 2 1, .fermat 839 2 1, .fermat 853 2 1, .fermat 857 2 1]

theorem primePowerPrefixRows03_check :
    primePowerPrefixRows03.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
