"""Enumerate small square divisors in products of consecutive primes squared plus one."""

from math import isqrt, prod


def primes_through(bound):
    return [n for n in range(2, bound + 1) if all(n % d for d in range(2, isqrt(n) + 1))]


def main():
    primes = primes_through(1000)
    hits = []
    primorial = 1
    for n in range(33):
        value = primorial**2 + 1
        for q in primes:
            if value % (q*q) == 0:
                hits.append((n, q, value // (q*q)))
        primorial *= primes[n]
    assert prod(primes[:9]) == 223092870
    assert (9, 29, 59180057841661) in hits
    print("n in [0,32], prime square bases up to 1000")
    for n, q, cofactor in hits:
        print(f"n={n} square={q}^2 cofactor={cofactor}")


if __name__ == "__main__":
    main()
