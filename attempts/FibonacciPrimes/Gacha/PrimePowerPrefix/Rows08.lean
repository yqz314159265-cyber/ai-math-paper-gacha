import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows08 : List PrimePowerPrefixRow :=
  [.divisor 1787 185849, .divisor 1789 10733, .fermat 1801 2 1, .divisor 1811 13209433, .divisor 1823 83857, .divisor 1831 98873, .divisor 1847 210557, .divisor 1861 266941977317457911569, .divisor 1867 3733, .divisor 1871 295272078293, .divisor 1873 983105875629276913, .divisor 1877 16721026558358821, .divisor 1879 22549, .divisor 1889 117487016927244645982960577, .divisor 1901 6027424661, .divisor 1907 72902608153833070067269, .divisor 1913 38261, .divisor 1931 903709, .divisor 1933 307188493, .divisor 1949 180775607040585341, .divisor 1951 35117, .divisor 1973 2758253, .divisor 1979 20757919503709, .divisor 1987 13248719411197, .divisor 1993 478321, .divisor 1997 6217875683186937005424197, .divisor 1999 19229004689, .divisor 2003 9245488177073, .divisor 2011 3044653, .divisor 2017 833263537298228663849, .divisor 2027 121621, .divisor 2029 4057]

theorem primePowerPrefixRows08_check :
    primePowerPrefixRows08.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
