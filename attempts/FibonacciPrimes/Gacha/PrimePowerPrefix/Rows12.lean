import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows12 : List PrimePowerPrefixRow :=
  [.divisor 2789 32983257684028328069860589986686629, .divisor 2791 1557377, .divisor 2797 620933, .divisor 2801 157024061, .divisor 2803 8097870694122404929, .divisor 2819 580173228699562474692169757, .divisor 2833 50993, .divisor 2837 919189, .divisor 2843 152101511914550909, .divisor 2851 14868270374656179113, .divisor 2857 114281, .divisor 2861 1167289, .divisor 2879 264522521, .divisor 2887 11549, .divisor 2897 55778837, .divisor 2903 58061, .divisor 2909 93089, .divisor 2917 116681, .divisor 2927 8963703341, .divisor 2939 213137359891115097078751633, .divisor 2953 112213, .divisor 2957 3791004109, .divisor 2963 101767603978409, .fermat 2969 2 1]

theorem primePowerPrefixRows12_check :
    primePowerPrefixRows12.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
