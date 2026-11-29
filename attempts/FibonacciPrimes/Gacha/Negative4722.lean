import Gacha.Index
import Gacha.Negative4722.Group00
import Gacha.Negative4722.Group01
import Gacha.Negative4722.Group02
import Gacha.Negative4722.Group03
import Gacha.Negative4722.Group04
import Gacha.Negative4722.Group05
import Gacha.Negative4722.Group06
import Gacha.Negative4722.Group07
import Gacha.Negative4722.Group08
import Gacha.Negative4722.Group09
import Gacha.Negative4722.Group10
import Gacha.Negative4722.Group11
import Gacha.Negative4722.Group12
import Gacha.Negative4722.Group13
import Gacha.Negative4722.Group14
import Gacha.Negative4722.Group15

namespace MathGacha

theorem noFibPrimeFrom2972Through4722 {n : ℕ} (hlo : 2972≤n) (hhi : n≤4722) :
    ¬ (Nat.fib n).Prime := by
  intro hprime
  have hp := (fib_prime_index_prime_or_four hprime).resolve_right (by omega)
  by_cases h0 : n≤3108
  · exact fib4722NoPrimeBlock00 hp (by omega) h0 hprime
  by_cases h1 : n≤3220
  · exact fib4722NoPrimeBlock01 hp (by omega) h1 hprime
  by_cases h2 : n≤3328
  · exact fib4722NoPrimeBlock02 hp (by omega) h2 hprime
  by_cases h3 : n≤3448
  · exact fib4722NoPrimeBlock03 hp (by omega) h3 hprime
  by_cases h4 : n≤3538
  · exact fib4722NoPrimeBlock04 hp (by omega) h4 hprime
  by_cases h5 : n≤3630
  · exact fib4722NoPrimeBlock05 hp (by omega) h5 hprime
  by_cases h6 : n≤3732
  · exact fib4722NoPrimeBlock06 hp (by omega) h6 hprime
  by_cases h7 : n≤3850
  · exact fib4722NoPrimeBlock07 hp (by omega) h7 hprime
  by_cases h8 : n≤3942
  · exact fib4722NoPrimeBlock08 hp (by omega) h8 hprime
  by_cases h9 : n≤4056
  · exact fib4722NoPrimeBlock09 hp (by omega) h9 hprime
  by_cases h10 : n≤4158
  · exact fib4722NoPrimeBlock10 hp (by omega) h10 hprime
  by_cases h11 : n≤4270
  · exact fib4722NoPrimeBlock11 hp (by omega) h11 hprime
  by_cases h12 : n≤4396
  · exact fib4722NoPrimeBlock12 hp (by omega) h12 hprime
  by_cases h13 : n≤4512
  · exact fib4722NoPrimeBlock13 hp (by omega) h13 hprime
  by_cases h14 : n≤4636
  · exact fib4722NoPrimeBlock14 hp (by omega) h14 hprime
  exact fib4722NoPrimeBlock15 hp (by omega) hhi hprime

end MathGacha
