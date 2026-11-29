import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows10 : List PrimePowerPrefixRow :=
  [.divisor 2293 13757, .divisor 2297 45202741056653, .fermat 2309 2 1, .divisor 2311 32353, .divisor 2333 81575677, .fermat 2339 2 1, .divisor 2341 4934205293, .divisor 2347 2524164812058553, .divisor 2351 1551661, .divisor 2357 4202691924603973, .divisor 2371 252508403473, .divisor 2377 2457817, .divisor 2381 80953, .divisor 2383 7462906334138869, .divisor 2389 128461119916890112649244158680321, .fermat 2393 2 1, .divisor 2399 58108577, .divisor 2411 81973, .divisor 2417 476037817, .divisor 2423 14537, .divisor 2437 20099504085842506688472040548209, .divisor 2441 18562042252652787841, .divisor 2447 518856799773908413, .divisor 2459 1588513, .divisor 2467 4933, .divisor 2473 4451401, .divisor 2477 653929, .divisor 2503 15017, .divisor 2521 188748495207800592509845140106662160297, .divisor 2531 20249, .divisor 2539 5077, .divisor 2543 296003490885035937887642897113138704541280842229]

theorem primePowerPrefixRows10_check :
    primePowerPrefixRows10.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
