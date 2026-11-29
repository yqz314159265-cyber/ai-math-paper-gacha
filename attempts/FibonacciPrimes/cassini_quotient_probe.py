"""Check both branches of the Cassini lift with fast doubling modulo p²."""

import argparse
import hashlib
import json
from math import isqrt


def primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for q in range(2, isqrt(bound) + 1):
        if sieve[q]:
            sieve[q*q::q] = bytes((bound - q*q) // q + 1)
    return (p for p in range(7, bound+1) if sieve[p])


def fib_pair(n, modulus):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c = a * (2 * b - a) % modulus
        d = (a * a + b * b) % modulus
        a, b = (c, d) if bit == "0" else (d, (c+d) % modulus)
    return a, b


def check(limit):
    counts = {"split": 0, "inert": 0}
    examples = []
    zero_lifts = []
    rows_hash = hashlib.sha256()
    for p in primes(limit):
        modulus = p * p
        sign = -1 if p % 5 in (2, 3) else 1
        x, succ = fib_pair(p, modulus)
        m = (succ - x) % modulus if sign == 1 else succ
        if x % p != sign % p or m % p or (2*sign*(x-sign)-m) % modulus:
            raise ValueError((p, sign, x, m))
        counts["inert" if sign == -1 else "split"] += 1
        if m == 0:
            zero_lifts.append(p)
        row = [p, sign, x, m, m // p]
        rows_hash.update((json.dumps(row, separators=(",", ":")) + "\n").encode("ascii"))
        if len(examples) < 8:
            examples.append(row)
    return {"max_index": limit, "branches": counts, "zero_lifts": zero_lifts,
            "first_rows_p_sign_Fp_Fneighbor_quotient": examples, "rows_sha256": rows_hash.hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-index", type=int, default=100000)
    args = parser.parse_args()
    if args.max_index < 7:
        parser.error("max-index must be at least 7")
    print(json.dumps(check(args.max_index), indent=2))
