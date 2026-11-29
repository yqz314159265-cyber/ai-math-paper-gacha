import Gacha.PrimePowerPrefix.RowsBase

namespace MathGacha

def primePowerPrefixRows01 : List PrimePowerPrefixRow :=
  [.fermat 199 2 397, .fermat 211 2 1, .fermat 223 2 1, .fermat 227 2 1, .fermat 229 2 2749, .fermat 233 2 1, .fermat 239 2 1, .fermat 241 2 1, .fermat 251 2 1, .fermat 257 2 1, .fermat 263 2 1, .fermat 269 2 5381, .fermat 271 2 1, .fermat 277 2 1, .fermat 281 2 1, .fermat 283 2 1, .fermat 293 2 1, .fermat 307 2 1, .fermat 311 2 1, .fermat 313 2 1, .fermat 317 2 1, .fermat 331 2 29129, .fermat 337 2 673, .fermat 347 2 1, .fermat 349 2 1, .fermat 353 2 1, .fermat 367 2 1, .fermat 373 2 1, .fermat 379 2 1, .fermat 383 2 1, .fermat 389 2 1, .fermat 397 2 1]

theorem primePowerPrefixRows01_check :
    primePowerPrefixRows01.all primePowerPrefixRowCheck = true := by decide +kernel

end MathGacha
