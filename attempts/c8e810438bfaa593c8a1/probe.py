"""Find novel prime factors without factoring large Franel numbers.

Run: python probe.py --max-n 160 --orders 3 4 5 6 7 8
"""
import argparse
from math import comb, gcd


def franel(order, index):
    return sum(comb(index, k) ** order for k in range(index + 1))


def new_part(term, previous_product):
    residual = term
    while (shared := gcd(residual, previous_product)) > 1:
        residual //= shared
    return residual


def investigate(order, limit, primes):
    terms = [franel(order, n) for n in range(limit + 1)]
    previous = 1
    missing = []
    for n, term in enumerate(terms[1:], 1):
        residual = new_part(term, previous)
        assert term % residual == 0 and gcd(residual, previous) == 1
        if residual == 1:
            missing.append(n)
        previous *= term
    for p in primes:
        for n, term in enumerate(terms):
            assert (term - terms[n % p] * terms[n // p]) % p == 0
        first = next((n for n, term in enumerate(terms[1:], 1) if term % p == 0), None)
        assert first is None or first < p
        if (order - 1) % (p - 1) == 0 and p > 2:
            assert first is None
        if order % (p - 1) == 0 and p <= limit + 1:
            assert first == p - 1
    print(f"r={order}: n=1..{limit}, indices without a fresh prime {missing}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=160)
    parser.add_argument("--orders", nargs="+", type=int, default=list(range(3, 9)))
    args = parser.parse_args()
    if args.max_n < 1 or min(args.orders) < 1:
        parser.error("use positive orders and a positive maximum index")
    primes = [p for p in range(2, 102) if all(p % d for d in range(2, p) if d * d <= p)]
    for r in args.orders:
        investigate(r, args.max_n, primes)
    print(f"digit and first-occurrence checks used {len(primes)} primes through {primes[-1]}")


if __name__ == "__main__":
    main()
