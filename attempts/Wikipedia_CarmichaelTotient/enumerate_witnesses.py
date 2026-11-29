"""Exact finite check of the explicit Carmichael-totient witnesses.

AI-generated on 2026-11-29. Based on the upstream
FormalConjectures/Wikipedia/CarmichaelTotient.lean statement.
No external packages are used.
"""

from __future__ import annotations

import json
from pathlib import Path


LIMIT = 100_000


def totients_up_to(limit: int) -> list[int]:
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for multiple in range(p, limit + 1, p):
                phi[multiple] -= phi[multiple] // p
    return phi


def main() -> None:
    phi = totients_up_to(2 * LIMIT)
    counts = {"odd": 0, "twice_odd": 0, "replace_two": 0, "replace_three": 0}
    uncovered = []

    for n in range(1, LIMIT + 1):
        if n % 2 == 1:
            m = 2 * n
            case = "odd"
        elif n % 4 == 2:
            m = n // 2
            assert m % 2 == 1
            case = "twice_odd"
        elif n % 3:
            m = 3 * (n // 2)
            case = "replace_two"
        elif n % 9:
            m = 2 * (n // 3)
            case = "replace_three"
        else:
            assert n % 36 == 0
            uncovered.append(n)
            continue
        assert m != n and phi[m] == phi[n]
        counts[case] += 1
    assert uncovered == list(range(36, LIMIT + 1, 36))

    summary = {
        "limit_inclusive": LIMIT,
        "witness_counts": counts,
        "covered_inputs_total": sum(counts.values()),
        "uncovered_multiples_of_36": len(uncovered),
        "first_uncovered_examples": uncovered[:8],
        "method": "exact Euler-totient sieve and direct witness equality checks",
    }
    out = Path(__file__).with_name("enumeration_results.json")
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
