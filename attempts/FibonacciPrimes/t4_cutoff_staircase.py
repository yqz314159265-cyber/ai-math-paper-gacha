#!/usr/bin/env python3
"""Exact small probe of Fibonacci prime-factor cutoff jumps through 10p.

For each prime index p, this checks every prime q <= floor(9.9p), computing
F_p mod q by fast doubling. The existing congruences imply that a prime
factor q must be q = 2jp +/- 1 and q = 1 mod 4. In the interval q < 10p-1,
the only surviving candidates are 2p-1, 4p+1, 6p-1, 8p+1. The probe is a
finite cross-check, not a proof of the congruence theorem or an asymptotic.
"""
from __future__ import annotations

import json
from pathlib import Path

INDEX_BOUND = 3000
SCALE_TENTHS = (19, 20, 39, 40, 41, 59, 60, 79, 80, 81, 99)


def prime_flags(n: int) -> bytearray:
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    p = 2
    while p * p <= n:
        if flags[p]:
            flags[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
        p += 1
    return flags


def fib_mod(n: int, m: int) -> int:
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c = a * ((2 * b - a) % m) % m
        d = (a * a + b * b) % m
        a, b = (c, d) if bit == "0" else (d, (c + d) % m)
    return a


def main() -> None:
    flags = prime_flags(10 * INDEX_BOUND)
    ps = [p for p in range(11, INDEX_BOUND + 1, 2) if flags[p]]
    scales = []
    checked_moduli = 0
    examples = {2: [], 4: [], 6: [], 8: []}
    observed = {s: {k: 0 for k in (2, 4, 6, 8)} for s in SCALE_TENTHS}

    for p in ps:
        boundary = (2 * p - 1, 4 * p + 1, 6 * p - 1, 8 * p + 1)
        max_y = 99 * p // 10
        assert max_y < 10 * p - 1
        found = []
        for q in range(3, max_y + 1, 2):
            if flags[q]:
                checked_moduli += 1
                if fib_mod(p, q) == 0:
                    found.append(q)
        if any(q not in boundary for q in found):
            raise AssertionError({"p": p, "unexpected_factor": found, "allowed": boundary})
        active_candidates = {2: boundary[0], 4: boundary[1], 6: boundary[2], 8: boundary[3]}
        for k, q in active_candidates.items():
            if q in found and len(examples[k]) < 5:
                examples[k].append({"p": p, "q": q, "p_mod_5": p % 5})
        for scale10 in SCALE_TENTHS:
            y = scale10 * p // 10
            for k, q in active_candidates.items():
                if q <= y and q in found:
                    observed[scale10][k] += 1

    for scale10 in SCALE_TENTHS:
        scales.append({
            "cutoff_scale_tenths": scale10,
            "active_counts_by_boundary_multiplier": {
                str(k): observed[scale10][k] for k in (2, 4, 6, 8)
            },
            "indices_with_any_active_boundary": sum(
                1 for p in ps if any(
                    q <= scale10 * p // 10 and fib_mod(p, q) == 0 and flags[q]
                    for q in (2 * p - 1, 4 * p + 1, 6 * p - 1, 8 * p + 1)
                )
            ),
        })

    result = {
        "scope": f"prime indices 11 <= p <= {INDEX_BOUND}",
        "arithmetic": "Exact prime sieve and exact modular fast-doubling; no floating point and no full F_p factorization.",
        "prime_moduli_checked": checked_moduli,
        "candidate_window": "All prime q <= floor(9.9p) were checked; observed divisors were a subset of {2p-1,4p+1,6p-1,8p+1}.",
        "cutoff_scales_tenths": list(SCALE_TENTHS),
        "observed_examples_for_each_new_boundary": examples,
        "scale_counts": scales,
        "input_lemma_for_future_formalization": "For p>5 prime and q prime dividing F_p: p | q-1 or p | q+1; q=1 mod 4. Therefore q=2jp±1 with even multiplier 2j, and q=1 mod 4 forces q=2p-1,4p+1,6p-1,8p+1 whenever q<10p-1.",
        "limitation": "Finite verification through p=3000 only; counts are not density estimates and do not imply Fibonacci-prime infinitude.",
    }
    out = json.dumps(result, indent=2) + "\n"
    path = Path(__file__).with_name("t4_cutoff_staircase_results.json")
    path.write_text(out, encoding="utf-8")
    print(out, end="")


if __name__ == "__main__":
    main()
