import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows00 : List PrimePowerPrefixRow :=
  [.unit 2, .fermat 19 2 1, .fermat 31 2 1, .fermat 37 2 1, .fermat 41 2 1, .fermat 53 2 1, .fermat 59 2 353, .fermat 61 2 1, .fermat 67 2 1, .fermat 71 2 1, .fermat 73 2 1, .fermat 79 2 1, .fermat 89 2 1069, .fermat 97 2 193, .fermat 101 2 1, .fermat 103 2 1, .fermat 107 2 1, .fermat 109 2 1, .fermat 113 2 1, .fermat 127 2 1, .fermat 139 2 1, .fermat 149 2 1, .fermat 151 2 1, .fermat 157 2 1, .fermat 163 2 1, .fermat 167 2 1, .fermat 173 2 1, .fermat 179 2 21481, .fermat 181 2 1, .fermat 191 2 1, .fermat 193 2 1, .fermat 197 2 1]

theorem primePowerPrefixRows00_check :
    primePowerPrefixRows00.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
