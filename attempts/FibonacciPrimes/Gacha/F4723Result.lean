import Gacha.CubicTraceOrder
import Gacha.F4723TraceData
import Gacha.F4723RecursiveFactors

namespace MathGacha

/-- The 987-digit Fibonacci value is prime. Its large auxiliary prime is
certified recursively and both signed-branch discriminants are checked. -/
theorem fib4723_prime : (Nat.fib 4723).Prime := by
  rw [fib4723Value]
  exact primeOfCubicTraceOrder (by decide +kernel : 1 < fib4723N)
    (by decide +kernel : 3 ≤ fib4723G) fib4723Factorization fib4723CubicBound
    (fib4723TraceCertificate f4723PrimeR)
    fib4723DiscriminantsNonsquare.1 fib4723DiscriminantsNonsquare.2

end MathGacha
