import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows07 : List PrimePowerPrefixRow :=
  [.divisor 1553 195677, .divisor 1559 134918977, .divisor 1567 6269, .divisor 1571 12569, .divisor 1579 37235977, .divisor 1583 9497, .divisor 1597 11144839714262653068143078433637, .divisor 1601 12348378932261, .divisor 1607 151057, .divisor 1609 3217, .divisor 1613 9677, .divisor 1619 79827644441, .divisor 1621 223697, .divisor 1627 3253, .divisor 1637 14131063418369, .divisor 1657 3313, .divisor 1663 3751729, .divisor 1667 134215974493, .divisor 1669 169179853, .divisor 1693 44017, .divisor 1697 15728746321, .divisor 1699 10193, .divisor 1709 190101891523194401, .divisor 1721 2643071134059286957230390570001873, .divisor 1723 837377, .divisor 1733 227020784295095117814792847786647152126874717673, .fermat 1741 2 1, .divisor 1747 95759411919557917, .divisor 1753 44035361, .divisor 1759 3517, .divisor 1777 7109, .divisor 1783 222457777]

theorem primePowerPrefixRows07_check :
    primePowerPrefixRows07.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
