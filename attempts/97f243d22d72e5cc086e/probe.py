#!/usr/bin/env python3
"""Reproducible base-2 Wieferich checks for odd primes through a bound.

Standard library only.  It reports p^2 and p^3 divisibility of 2^(p-1)-1,
normalized Fermat quotients, and independently calculated multiplicative
orders modulo p, p^2, p^3 for selected primes.
"""
from __future__ import annotations

import argparse
import json
from time import perf_counter


def primes_through(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            start = p * p
            sieve[start : n + 1 : p] = b"\x00" * (((n - start) // p) + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def factor(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def order_mod_2_prime_power(p: int, exponent: int) -> int:
    """Compute ord_(p^exponent)(2) by reducing the known group exponent."""
    modulus = p**exponent
    order = (p - 1) * p ** (exponent - 1)
    for ell in factor(order):
        while order % ell == 0 and pow(2, order // ell, modulus) == 1:
            order //= ell
    assert pow(2, order, modulus) == 1
    return order


def quotient_data(p: int) -> dict[str, int | bool]:
    # Fermat's theorem gives residue 1 mod p; representatives recover the
    # quotient modulo p^2, then successively the quotients modulo p and p^2.
    r2 = pow(2, p - 1, p**2)
    r3 = pow(2, p - 1, p**3)
    assert (r2 - 1) % p == 0 and (r3 - 1) % p == 0
    qmodp = ((r2 - 1) // p) % p
    qmodp2 = ((r3 - 1) // p) % (p**2)
    assert qmodp2 % p == qmodp
    return {
        "p": p,
        "pow_mod_p2": r2,
        "pow_mod_p3": r3,
        "fermat_quotient_mod_p": qmodp,
        "second_quotient_mod_p2": qmodp2,
        "third_quotient_mod_p_if_wieferich": (qmodp2 // p if qmodp == 0 else None),
        "wieferich_p2": r2 == 1,
        "order3_wieferich_p3": r3 == 1,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=1_000_000)
    args = parser.parse_args()
    if args.limit < 5:
        raise SystemExit("--limit must be at least 5")
    t0 = perf_counter()
    ps = [p for p in primes_through(args.limit) if p != 2]
    ordinary = []
    order3 = []
    for p in ps:
        # Check both powers by modular exponentiation, without constructing
        # the enormous integer 2^(p-1).
        x2 = pow(2, p - 1, p * p)
        x3 = pow(2, p - 1, p * p * p)
        if x2 == 1:
            ordinary.append(p)
        if x3 == 1:
            order3.append(p)
    elapsed = perf_counter() - t0

    special = [3, 5, 1093, 3511]
    special_rows = [quotient_data(p) for p in special]
    small = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    order_rows = []
    for p in small + [1093, 3511]:
        orders = [order_mod_2_prime_power(p, e) for e in (1, 2, 3)]
        row = {"p": p, "ord_p": orders[0], "ord_p2": orders[1], "ord_p3": orders[2]}
        if p < 100:
            # Direct iteration is an algorithmically separate check for small p.
            direct = []
            for e in (1, 2, 3):
                modulus = p**e
                x = 1
                for k in range(1, (p - 1) * p ** (e - 1) + 1):
                    x = (2 * x) % modulus
                    if x == 1:
                        direct.append(k)
                        break
            row["direct_orders"] = direct
            assert direct == orders
        # Order lifting: each lift multiplies by p exactly when the preceding
        # exponent's Fermat quotient is nonzero modulo p.
        assert orders[1] // orders[0] in (1, p)
        assert orders[2] // orders[1] in (1, p)
        row["verified_lifts"] = [orders[1] // orders[0], orders[2] // orders[1]]
        order_rows.append(row)

    print(json.dumps({
        "bound": args.limit,
        "odd_prime_count": len(ps),
        "base2_wieferich_p2_primes": ordinary,
        "base2_order3_wieferich_p3_primes": order3,
        "special_quotients": special_rows,
        "order_comparison": order_rows,
        "elapsed_seconds": round(elapsed, 6),
    }, indent=2))


if __name__ == "__main__":
    main()
