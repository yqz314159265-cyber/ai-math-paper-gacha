from __future__ import annotations

import argparse
import json
from math import comb, isqrt


def primes(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def check(p):
    modulus = p ** 5
    first = second = third = 1
    total = 0
    local = {}
    for k in range(p):
        term = first * second * third ** 2
        if p <= 31:
            assert term == comb(p, k) * comb(p - 1, k) * comb(p + k - 1, k) ** 2
        total += term
        if k:
            inv = pow(k, -1, modulus)
            local[k] = (-p**3 * inv**3 + p**4 * inv**4) % modulus
            assert term % modulus == local[k]
        first = first * (p - k) // (k + 1)
        second = second * (p - 1 - k) // (k + 1)
        third = third * (p + k) // (k + 1)
    for k in range(1,p):
        assert (local[k] + local[p-k]) % modulus == 5 * p**4 * pow(k,-4,modulus) % modulus
    return {'p': p, 'residue': total % modulus,
            'fifth_quotient_mod_p': ((total-1) // modulus) % p if total % modulus == 1 else None}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', type=int, default=499)
    args = parser.parse_args()
    rows = [check(p) for p in primes(args.bound)]
    eligible = [r for r in rows if r['p'] >= 5]
    assert all(r['residue']==1 for r in eligible)
    print(json.dumps({'bound': args.bound, 'eligible_primes': len(eligible),
                      'checked_nonzero_summands': sum(r['p']-1 for r in eligible),
                      'excluded_small_primes': [r for r in rows if r['p'] < 5],
                      'eligible_results': eligible},indent=2))


if __name__ == '__main__':
    main()
