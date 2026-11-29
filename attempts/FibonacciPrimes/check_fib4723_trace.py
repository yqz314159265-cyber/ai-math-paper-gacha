#!/usr/bin/env python3
"""Replay the recursive and reciprocal-trace certificates for F_4723."""
from __future__ import annotations

import json
import math
from pathlib import Path

from check_fib_lucas import fib_list, trial_prime


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def dickson(t: int, exponent: int, modulus: int) -> int:
    """Compute D_n(t) for D_0=2 and D_1=t by binary doubling."""
    x, y = 2 % modulus, t % modulus
    for bit in bin(exponent)[2:]:
        middle = (x * y - t) % modulus
        if bit == "1":
            x, y = middle, (y * y - 2) % modulus
        else:
            x, y = (x * x - 2) % modulus, middle
    return x


def verify_auxiliary(r: int) -> int:
    path = Path(__file__).with_name("fib4723_recursive_certificate.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    require(r == int(data["R"]), "R does not match the Fibonacci recurrence")
    known = {int(q) for q in data["small_prime_leaves"]}
    require(all(trial_prime(q) for q in known), "A small leaf is composite")
    for node in data["lucas_nodes"]:
        n, a = int(node["n"]), int(node["witness"])
        factors = [(int(q), int(e)) for q, e in node["factors"]]
        require(n > 2 and all(q in known and e > 0 for q, e in factors),
                f"Uncertified input in Lucas node {n}")
        require(math.prod(q**e for q, e in factors) == n - 1, f"Factorization at {n}")
        require(pow(a, n - 1, n) == 1, f"Full order test at {n}")
        require(all(pow(a, (n - 1) // q, n) != 1 for q, _ in factors),
                f"Proper order test at {n}")
        known.add(n)

    factors = list(map(int, data["order_factors"]))
    d, c, w = (int(data[key]) for key in ("order_d", "cofactor_c", "witness_w"))
    require(all(q in known for q in factors) and math.prod(factors) == d, "Order factors")
    require(r == d * c + 1 and r < d**3, "Auxiliary cubic cutoff")
    require(w == pow(int(data["base"]), c, r) and pow(w, d, r) == 1, "Auxiliary witness")
    require(all(math.gcd(pow(w, d // q, r) - 1, r) == 1 for q in set(factors)),
            "Auxiliary unit test")
    product, total = divmod(c, d)
    delta = total**2 - 4 * product
    require(delta < 0 or math.isqrt(delta)**2 != delta, "Auxiliary discriminant is square")
    return len(data["lucas_nodes"])


def main() -> None:
    fib = fib_list(4723)
    n = fib[4723]
    lucas = fib[786] + fib[788]
    r, remainder = divmod(lucas**2 + 1, 2)
    require(remainder == 0 and trial_prime(4723), "Auxiliary setup")
    nodes = verify_auxiliary(r)
    g = 4723 * r
    c, remainder = divmod(n + 1, g)
    require(remainder == 0 and n < (g - 1)**3, "Fibonacci cubic cutoff")
    t = dickson(-7 * pow(3, -1, n) % n, c, n)
    require(dickson(t, g, n) == 2, "Full trace test")
    for q in (4723, r):
        require(math.gcd(dickson(t, g // q, n) - 2, n) == 1, "Proper trace test")
    product, total = divmod(c, g)
    discriminants = [total**2 + 4 * product, (g - total)**2 + 4 * (product + 1)]
    require(all(math.isqrt(z)**2 != z for z in discriminants), "Square among signed discriminants")
    print(f"F_4723 has {len(str(n))} digits. Checked {nodes} recursive Lucas nodes, "
          f"the {len(str(r))}-digit auxiliary prime, both trace tests, and both nonsquare discriminants.")


if __name__ == "__main__":
    main()
