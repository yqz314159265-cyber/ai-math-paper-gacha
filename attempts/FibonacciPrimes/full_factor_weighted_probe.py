"""Bounded numerical check of the prime-index Fibonacci weighted-factor identity.

Only complete factorizations are included: returned factors must all pass
SymPy's primality check and their powers must multiply back to F_p. A total
time budget is checked between indices. One hard factorization can exceed it,
so run this with a modest maximum index and stop the process if needed.

This is finite computational evidence, not a proof or an infinitude argument.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from dataclasses import asdict, dataclass


@dataclass
class Row:
    p: int
    factors: list[tuple[int, int]]
    positive_count: int
    negative_count: int
    signed_sum: int
    sign_product: int
    fib_mod_p_ok: bool
    fib_mod_p2_ok: bool
    quotient_mod_p: int
    twice_sum_mod_p: int
    quotient_ok: bool


def is_prime_small(n: int) -> bool:
    """Trial division suffices for the bounded prime-index loop."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def fib(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def complete_factorization(n: int) -> dict[int, int] | None:
    import sympy
    factors = {int(q): int(e) for q, e in sympy.factorint(n).items()}
    if any(e < 1 or not sympy.isprime(q) for q, e in factors.items()):
        return None
    if math.prod(q**e for q, e in factors.items()) != n:
        return None
    return factors


def analyze(p: int, factors: dict[int, int]) -> Row:
    fp = fib(p)
    nplus = nminus = signed_sum = 0
    for q, exponent in factors.items():
        if (q + 1) % p == 0:
            eps = -1
            k = (q + 1) // p
            nminus += exponent
        elif (q - 1) % p == 0:
            eps = 1
            k = (q - 1) // p
            nplus += exponent
        else:
            raise AssertionError(f"rank progression failed: p={p}, q={q}")
        signed_sum += exponent * eps * k

    sign_product = -1 if nminus % 2 else 1
    modp = fp % p == sign_product % p
    modp2 = fp % (p * p) == (sign_product * (1 + p * signed_sum)) % (p * p)

    # The Cassini lift predicts F_(p-epsilon)/p = 2*sum(epsilon_q*k_q) mod p,
    # where epsilon is the quadratic-character sign of five at p.
    eps_index = -1 if p % 5 in (2, 3) else 1
    neighbor = fib(p - eps_index)
    if neighbor % p:
        raise AssertionError(f"expected p | F_(p-epsilon), got p={p}")
    quotient = (neighbor // p) % p
    twice_sum = (2 * signed_sum) % p
    return Row(
        p=p,
        factors=sorted(factors.items()),
        positive_count=nplus,
        negative_count=nminus,
        signed_sum=signed_sum,
        sign_product=sign_product,
        fib_mod_p_ok=modp,
        fib_mod_p2_ok=modp2,
        quotient_mod_p=quotient,
        twice_sum_mod_p=twice_sum,
        quotient_ok=quotient == twice_sum,
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-index", type=int, default=300)
    parser.add_argument("--max-total-seconds", type=float, default=15.0)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    started = time.monotonic()
    rows: list[Row] = []
    skipped: list[int] = []
    for p in range(7, args.max_index + 1):
        if not is_prime_small(p) or p == 5:
            continue
        if time.monotonic() - started >= args.max_total_seconds:
            skipped.extend(
                n for n in range(p, args.max_index + 1)
                if is_prime_small(n) and n > 5
            )
            break
        factors = complete_factorization(fib(p))
        if factors is None:
            skipped.append(p)
            continue
        row = analyze(p, factors)
        if not (row.fib_mod_p_ok and row.fib_mod_p2_ok and row.quotient_ok):
            raise AssertionError(f"identity check failed: {row}")
        rows.append(row)

    if args.json:
        print(json.dumps({
            "max_index": args.max_index,
            "max_total_seconds": args.max_total_seconds,
            "complete_factorizations": [asdict(r) for r in rows],
            "skipped_indices": skipped,
        }, indent=2))
    else:
        print(f"Complete factorizations: {len(rows)}; skipped/unverified: {skipped}")
        for r in rows:
            print(
                f"p={r.p:4d} factors={r.factors} Npos={r.positive_count} "
                f"Nneg={r.negative_count} S={r.signed_sum} epsProd={r.sign_product:+d} "
                f"modp={r.fib_mod_p_ok} modp2={r.fib_mod_p2_ok} "
                f"neighborQ={r.quotient_mod_p} 2S={r.twice_sum_mod_p} "
                f"quotient={r.quotient_ok}", flush=True
            )
        print(
            "Note: S, Npos, and Nneg count prime factors with multiplicity. "
            "A full factorization is a checkable finite certificate; skipped values "
            "say nothing about the conjecture."
        )


if __name__ == "__main__":
    main()
