#!/usr/bin/env python3
"""Replay the public negative certificates through index 2970."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GROUP_DIR = ROOT / "Gacha" / "Negative2970"
FACTOR_ROW = re.compile(
    r"fibCompositeOfFastFibDivisor\s+\(n:=(\d+)\)\s+\(d:=(\d+)\)\s+\(by decide \+kernel\)"
)
FERMAT_ROW = re.compile(
    r"have hcheck : fermatReject \(Nat\.fastFib (\d+)\) \d+ "
    r"\(Nat\.fastFib \d+\) 2 1 = true := by decide \+kernel"
)
RANGE_ROW = re.compile(
    r"theorem noFibPrimeRangeGroup\d\d \{n : ℕ\} "
    r"\(hnlo : (\d+) ≤ n\) \(hnhi : n ≤ (\d+)\)"
)


def primes_between(lo: int, hi: int) -> list[int]:
    is_prime = bytearray(b"\x01") * (hi + 1)
    is_prime[0:2] = b"\x00\x00"
    for p in range(2, int(hi**0.5) + 1):
        if is_prime[p]:
            is_prime[p * p : hi + 1 : p] = b"\x00" * (((hi - p * p) // p) + 1)
    return [n for n in range(lo, hi + 1) if is_prime[n]]


def fibonacci_values(hi: int) -> list[int]:
    values = [0, 1]
    for _ in range(hi - 1):
        values.append(values[-1] + values[-2])
    return values[: hi + 1]


def main() -> None:
    factors: list[tuple[int, int]] = []
    fermat_indices: list[int] = []
    ranges: list[tuple[int, int]] = []

    for group in range(17):
        source = GROUP_DIR / f"Group{group:02d}.lean"
        text = source.read_text(encoding="utf-8")
        factors.extend((int(n), int(d)) for n, d in FACTOR_ROW.findall(text))
        fermat_indices.extend(int(n) for n in FERMAT_ROW.findall(text))
        match = RANGE_ROW.search(text)
        if match is None:
            raise SystemExit(f"missing interval theorem in {source}")
        ranges.append((int(match.group(1)), int(match.group(2))))

    certified = sorted([n for n, _ in factors] + fermat_indices)
    expected = primes_between(1001, 2970)
    if certified != expected:
        raise SystemExit(
            f"prime-index enumeration differs: certified={len(certified)}, "
            f"expected={len(expected)}"
        )
    if len(factors) != 247 or len(fermat_indices) != 13:
        raise SystemExit(
            f"unexpected certificate counts: factors={len(factors)}, "
            f"Fermat={len(fermat_indices)}"
        )

    for (lo, hi), (next_lo, _) in zip(ranges, ranges[1:]):
        if next_lo != hi + 1:
            raise SystemExit(f"group intervals have a gap or overlap at {hi}/{next_lo}")
    if ranges[0][0] != 1001 or ranges[-1][1] != 2970:
        raise SystemExit(f"wrong interval endpoints: {ranges[0]} .. {ranges[-1]}")

    fib = fibonacci_values(2971)
    for n, divisor in factors:
        if not (1 < divisor < fib[n]) or fib[n] % divisor != 0:
            raise SystemExit(f"invalid divisor row: index={n}, divisor={divisor}")

    for n in fermat_indices:
        value = fib[n]
        if value.bit_length() > n:
            raise SystemExit(f"Fermat fuel is too small at index {n}")
        if pow(2, value, value) == 2 % value:
            raise SystemExit(f"Fermat row does not reject at index {n}")

    print(
        f"verified {len(factors)} proper divisors and {len(fermat_indices)} "
        f"Fermat rejections; the groups enumerate all {len(expected)} prime "
        "indices from 1001 through 2970"
    )
    print(f"group intervals: {ranges[0][0]}..{ranges[-1][1]} (17 contiguous groups)")


if __name__ == "__main__":
    main()
