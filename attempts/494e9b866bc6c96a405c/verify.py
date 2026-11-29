#!/usr/bin/env python3
"""Recompute the initial A331631 greedy blocks using only Python's stdlib.

This is a finite data check, not a proof that every seed eventually stops.
"""

from time import perf_counter


def first_stop(seed: int) -> tuple[int, list[int]]:
    exponent = 1
    while str(seed) not in str(seed * 3**exponent):
        exponent += 1
    return exponent, [seed * 3**j for j in range(exponent + 1)]


def main() -> None:
    start = perf_counter()
    used: set[int] = set()
    rows = []
    for _ in range(8):
        seed = 1
        while seed in used:
            seed += 1
        exponent, block = first_stop(seed)
        assert block[0] == seed
        assert str(seed) in str(block[-1])
        assert all(str(seed) not in str(value) for value in block[1:-1])
        assert len(set(block)) == len(block)
        assert not (set(block) & used)
        rows.append((seed, exponent, block))
        used.update(block)

    print("seed exponent block")
    for seed, exponent, block in rows:
        print(seed, exponent, ",".join(map(str, block)))
    print("terms_checked", len(used))
    print("pairwise_disjoint_blocks", True)
    print("all_stop_and_minimality_checks", True)
    print("elapsed_seconds", f"{perf_counter() - start:.6f}")


if __name__ == "__main__":
    main()
