import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows04 : List PrimePowerPrefixRow :=
  [.fermat 859 2 1, .fermat 863 2 1, .fermat 877 2 1, .fermat 881 2 1, .fermat 883 2 1, .fermat 887 2 1, .fermat 907 2 1, .fermat 911 2 1, .fermat 919 2 36761, .fermat 929 2 11149, .fermat 937 2 1, .fermat 941 2 1, .fermat 947 2 1, .fermat 953 2 1, .fermat 967 2 1, .fermat 971 2 1, .fermat 977 2 1, .fermat 983 2 1, .fermat 991 2 1, .fermat 997 2 1, .divisor 1009 2017, .divisor 1013 4374133, .divisor 1019 44006533, .divisor 1021 14293, .divisor 1031 35404541, .divisor 1033 20308781, .divisor 1039 8457461, .divisor 1049 84872012481121, .divisor 1051 116035312373, .divisor 1061 93514417, .divisor 1063 224221020017, .divisor 1069 2137]

theorem primePowerPrefixRows04_check :
    primePowerPrefixRows04.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
