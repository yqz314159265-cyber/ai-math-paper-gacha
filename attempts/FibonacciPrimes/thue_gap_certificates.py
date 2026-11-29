#!/usr/bin/env python3
"""Generate exact rational gap certificates for P(t,b)=2.

The proof certificate for a band [L,U] consists, for each of the three
real roots of x^3 - 15x + 20, of a reduced p/q in the corresponding root
interval and the integer P(p,q).  The script checks all certificate
inequalities with integers. Decimal Newton iteration only proposes rational
approximants.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import gcd
import argparse
import json
from pathlib import Path


TARGET = 10**1000
ROOT_PRECISION = 2250
Q_CAP = 10**1030
ROOT_INTERVALS = ((Fraction(-5), Fraction(-4)),
                  (Fraction(1), Fraction(2)),
                  (Fraction(5, 2), Fraction(3)))


def homogeneous_p(p: int, q: int) -> int:
    return p**3 - 15 * p * q**2 + 20 * q**3


@lru_cache(maxsize=None)
def root_approximation(lo: Fraction, hi: Fraction) -> Fraction:
    """Find a high-precision root; subsequent certificate checks are exact."""
    assert lo < hi
    assert homogeneous_p(lo.numerator, lo.denominator) * homogeneous_p(hi.numerator, hi.denominator) < 0
    with localcontext() as ctx:
        ctx.prec = ROOT_PRECISION
        x = (Decimal(lo.numerator) / Decimal(lo.denominator) +
             Decimal(hi.numerator) / Decimal(hi.denominator)) / 2
        for _ in range(20):
            x = x - (x**3 - 15*x + 20) / (3*x**2 - 15)
        assert lo < Fraction(x) < hi
        return Fraction(x)


def candidate_for_band(L: int, interval: tuple[Fraction, Fraction]):
    """Return (capacity,p,q,P(p,q)) maximizing the admissible U capacity."""
    root = root_approximation(*interval)
    q_max = min(L * L // 2, Q_CAP)
    best = None
    # A handful of exact best approximants near the allowed denominator cap
    # avoids enumerating potentially large partial quotients.
    q_limits = sorted({max(1, q_max // (2**j)) for j in range(8)}, reverse=True)
    for q_limit in q_limits:
        p, q = root.limit_denominator(q_limit).as_integer_ratio()
        if q <= 0 or gcd(abs(p), q) != 1 or q > q_max:
            continue
        if not interval[0] < Fraction(p, q) < interval[1]:
            continue
        P = homogeneous_p(p, q)
        assert P != 0
        capacity = min(q - 1, q * q // abs(P))
        if best is None or capacity > best[0]:
            best = (capacity, p, q, P)
    if best is None:
        raise ValueError(f"no certificate candidate for L={L}")
    return best


def make_band(L: int):
    candidates = [candidate_for_band(L, interval) for interval in ROOT_INTERVALS]
    capacity = min(c[0] for c in candidates)
    # Leave headroom before the maximal endpoint.  This prevents the next
    # band's lower endpoint from landing exactly on a CF denominator, where
    # the strict q>U condition would make adjacent maximal bands stall.
    if capacity < L:
        return None
    U = L + (capacity - L) // 2
    certs = [(p, q, P) for _, p, q, P in candidates]
    for p, q, P in certs:
        assert q > U
        assert 2 * q <= L * L
        assert U * abs(P) <= q * q
    return U, certs, capacity


def check_band(L: int, U: int, certs):
    assert L <= U
    for interval, (p, q, P) in zip(ROOT_INTERVALS, certs):
        assert gcd(abs(p), q) == 1
        assert interval[0] < Fraction(p, q) < interval[1]
        assert homogeneous_p(p, q) == P
        assert q > U and 2 * q <= L * L and U * abs(P) <= q * q


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", type=Path, help="write compact band data to this path")
    parser.add_argument("--verbose", action="store_true", help="print every rational certificate")
    args = parser.parse_args()
    bands = []
    L = 100
    while L <= TARGET:
        result = make_band(L)
        if result is None:
            if not bands:
                raise ValueError(f"no advancing certificate at initial L={L}")
            # Reassign some of the previous certified range to a new band
            # starting earlier.  This steps away from a continued-fraction
            # denominator gap while preserving a disjoint consecutive cover.
            oldL, oldU, certs, capacity = bands[-1]
            newU = max(oldL, (oldL + oldU) // 2)
            if newU == oldU:
                raise ValueError(f"cannot backtrack a singleton band at L={L}")
            bands[-1] = (oldL, newU, certs, capacity)
            L = newU + 1
            continue
        U, certs, capacity = result
        U = min(U, TARGET)
        check_band(L, U, certs)
        bands.append((L, U, certs, capacity))
        if U == TARGET:
            break
        L = U + 1

    print("All certificate checks use exact integer arithmetic.")
    print(f"Range covered: [{bands[0][0]}, {bands[-1][1]}]")
    print(f"Bands: {len(bands)}")
    for L, U, certs, _ in bands:
        print(f"[{L}, {U}]")
        if args.verbose:
            for label, (p, q, P) in zip(("[-5,-4]", "[1,2]", "[5/2,3]"), certs):
                print(f"  {label}: p={p}, q={q}, P={P}; "
                      f"q>U={q > U}, 2q<=L^2={2*q <= L*L}, U|P|<=q^2={U*abs(P) <= q*q}")
    if args.json:
        payload = [{"L": str(L), "U": str(U), "certs": [
            {"p": str(p), "q": str(q)} for p, q, _ in certs
        ]} for L, U, certs, _ in bands]
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="utf-8")
        print(f"Wrote compact certificate data: {args.json}")
    print("Coverage: every integer b from 100 through 10^1000 lies in exactly one listed band.")


if __name__ == "__main__":
    main()
