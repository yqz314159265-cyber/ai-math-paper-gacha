import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows02 : List PrimePowerPrefixRow :=
  [.fermat 401 2 1, .fermat 409 2 4909, .fermat 419 2 1, .fermat 421 2 1, .fermat 439 2 1, .fermat 443 2 1, .fermat 457 2 1, .fermat 461 2 1, .fermat 463 2 2777, .fermat 467 2 1, .fermat 479 2 1, .fermat 487 2 1, .fermat 491 2 1, .fermat 499 2 1, .fermat 503 2 1, .fermat 521 2 1, .fermat 523 2 1, .fermat 541 2 54101, .fermat 547 2 1, .fermat 557 2 1, .fermat 563 2 1, .fermat 577 2 1153, .fermat 587 2 1, .fermat 593 2 1, .fermat 599 2 1, .fermat 601 2 1, .fermat 607 2 1, .fermat 613 2 1, .fermat 617 2 1, .fermat 619 2 1, .fermat 631 2 1, .fermat 641 2 1]

theorem primePowerPrefixRows02_check :
    primePowerPrefixRows02.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
