import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows11 : List PrimePowerPrefixRow :=
  [.divisor 2549 14858874127827575003296838211568411786813, .divisor 2551 198977, .divisor 2557 5113, .divisor 2579 2119937, .fermat 2591 2 1, .fermat 2593 2 1, .divisor 2609 26826160657, .divisor 2617 5233, .divisor 2621 1739803602221, .divisor 2633 15797, .divisor 2647 37057, .divisor 2657 16213013, .divisor 2659 159541, .divisor 2663 1171721, .divisor 2671 357913, .divisor 2677 10709, .divisor 2683 16097, .divisor 2687 2187217, .divisor 2689 3182959869489932800788210258680174441, .divisor 2693 48473, .divisor 2699 16193, .divisor 2707 5413, .fermat 2711 2 1, .divisor 2713 2186677, .divisor 2719 5437, .divisor 2729 32749, .divisor 2731 731909, .divisor 2741 21929, .fermat 2749 2 1, .divisor 2753 55061, .divisor 2767 1643597, .divisor 2777 16246433057]

theorem primePowerPrefixRows11_check :
    primePowerPrefixRows11.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
