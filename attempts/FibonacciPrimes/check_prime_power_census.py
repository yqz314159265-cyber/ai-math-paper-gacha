#!/usr/bin/env python3
"""Replay the prime-index Fibonacci prime-power census through index 4723.

This uses only the Python standard library. It checks repository row data and
integer arithmetic; positive Fibonacci primality is anchored separately to the
named Lean classification/value theorems and is not recomputed here.
"""
from __future__ import annotations

from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
GACHA = ROOT / "attempts" / "FibonacciPrimes" / "Gacha"

OLD_BLOCK = re.compile(
    r"^def primePowerPrefixRows(\d+) : List PrimePowerPrefixRow :=\s*\[(.*?)\]",
    re.M | re.S,
)
OLD_ROW = re.compile(r"\.(unit|divisor|fermat)\s+(\d+)(?:\s+(\d+))?(?:\s+(\d+))?")
PAIR_BLOCK = re.compile(
    r"^def fib4722NegativeBlock(\d+) : List \(ℕ × ℕ\) :=\s*\[(.*?)\]",
    re.M | re.S,
)
PAIR_ROW = re.compile(r"\((\d+),\s*(\d+)\)")
LIST_DEF = re.compile(r"^def ([A-Za-z0-9_]+) : List ℕ :=\s*\[(.*?)\]", re.M | re.S)


def read_lean_list(path: Path, name: str) -> list[int]:
    text = path.read_text(encoding="utf-8")
    for match in LIST_DEF.finditer(text):
        if match.group(1) == name:
            return [int(x) for x in re.findall(r"\d+", match.group(2))]
    raise ValueError(f"List definition {name!r} not found in {path}")


def read_old_rows() -> list[dict[str, int | str]]:
    files = sorted((GACHA / "PrimePowerPrefix").glob("Rows[0-9][0-9].lean"))
    expected = [f"Rows{i:02}.lean" for i in range(13)]
    if [p.name for p in files] != expected:
        raise ValueError("Expected PrimePowerPrefix Rows00.lean through Rows12.lean")
    rows: list[dict[str, int | str]] = []
    for path in files:
        matches = OLD_BLOCK.findall(path.read_text(encoding="utf-8"))
        if len(matches) != 1:
            raise ValueError(f"Expected one prefix table in {path.name}")
        _, body = matches[0]
        for kind, p, x, y in OLD_ROW.findall(body):
            row: dict[str, int | str] = {"source": "prefix", "kind": kind, "p": int(p)}
            if kind == "divisor":
                row["d"] = int(x)
            elif kind == "fermat":
                row["a"], row["g"] = int(x), int(y)
            rows.append(row)
    return rows


def read_extension_rows() -> list[dict[str, int | str]]:
    group_dir = GACHA / "Negative4722"
    files = sorted(group_dir.glob("Group[0-9][0-9].lean"))
    expected = [f"Group{i:02}.lean" for i in range(16)]
    if [p.name for p in files] != expected:
        raise ValueError("Expected Negative4722 Group00.lean through Group15.lean")
    rows: list[dict[str, int | str]] = []
    for path in files:
        matches = PAIR_BLOCK.findall(path.read_text(encoding="utf-8"))
        if len(matches) != 1:
            raise ValueError(f"Expected one interval table in {path.name}")
        _, body = matches[0]
        rows.extend({"source": "extension", "kind": "fermat" if int(d) == 0 else "divisor",
                     "p": int(p), "d": int(d)} for p, d in PAIR_ROW.findall(body))
    return rows


def fibonacci_table(limit: int) -> list[int]:
    values = [0, 1]
    while len(values) <= limit:
        values.append(values[-1] + values[-2])
    return values


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def verify_row(row: dict[str, int | str], fib: list[int]) -> str:
    p = int(row["p"])
    n = fib[p]
    kind = str(row["kind"])
    if kind == "unit":
        if n != 1:
            raise ValueError(f"Unit row failed at index {p}: F_p is not 1")
        return "unit"
    if kind == "divisor":
        d = int(row.get("d", 0))
        if not (1 < d < n and n % d == 0):
            raise ValueError(f"Invalid proper divisor at index {p}")
        q = n // d
        if q <= 1:
            raise ValueError(f"Non-proper complementary factor at index {p}")
        g = gcd(d, q)
        if g != 1:
            raise ValueError(f"Divisor pair is not coprime at index {p}: gcd={g}")
        row["quotient"] = q
        row["pair_gcd"] = g
        return "divisor_coprime_split"
    if kind != "fermat":
        raise ValueError(f"Unknown row kind: {kind}")

    a = int(row.get("a", 2))
    stored_g = int(row.get("g", 1))
    if gcd(a, n) != 1:
        raise ValueError(f"Fermat base is not a unit at index {p}, base {a}")
    residue = pow(a, n - 1, n)
    # Lean uses Nat subtraction for residue - 1; in particular, 0 - 1 = 0.
    delta = max(residue - 1, 0)
    actual_g = gcd(delta, n)
    if actual_g != stored_g:
        raise ValueError(f"Fermat gcd mismatch at index {p}: {actual_g} != {stored_g}")
    row["power_residue"] = residue
    row["actual_g"] = actual_g
    if actual_g == 1:
        return "fermat_gcd_one"
    if not (1 < actual_g < n):
        raise ValueError(f"Fermat gcd is not a proper factor at index {p}: {actual_g}")
    q = n // actual_g
    if n % actual_g or gcd(actual_g, q) != 1:
        raise ValueError(f"Fermat split is not coprime at index {p}")
    row["quotient"] = q
    return "fermat_coprime_split"


def positive_indices() -> list[int]:
    core = read_lean_list(GACHA / "CertifiedPrefix.lean", "fibPrimeIndicesCoreThrough1000")
    candidates = read_lean_list(GACHA / "PrefixFermat.lean", "furtherPrimeCandidates")
    through_1000 = core + candidates
    through_2971 = through_1000 + [2971]
    through_4723 = through_2971 + [4723]
    text2971 = (GACHA / "Negative2970.lean").read_text(encoding="utf-8")
    text4723 = (GACHA / "Certified4723.lean").read_text(encoding="utf-8")
    if "def fibPrimeIndicesThrough2971 : List ℕ := fibPrimeIndicesThrough1000 ++ [2971]" not in text2971:
        raise ValueError("Unexpected through-2971 positive-index list definition")
    if "def fibPrimeIndicesThrough4723 : List ℕ := fibPrimeIndicesThrough2971 ++ [4723]" not in text4723:
        raise ValueError("Unexpected through-4723 positive-index list definition")
    return through_4723


def verify_positive_proof_anchors() -> list[str]:
    anchors = {
        "Gacha/CertifiedPrefix.lean": "theorem fib_prime_indices_through_1000",
        "Gacha/Negative2970.lean": "theorem fib_prime_indices_through_2971",
        "Gacha/Certified4723.lean": "theorem fib_prime_indices_through_4723",
        "Gacha/F2971Result.lean": "theorem fib2971Prime",
        "Gacha/F4723Result.lean": "theorem fib4723_prime",
    }
    for rel, declaration in anchors.items():
        if declaration not in (ROOT / "attempts" / "FibonacciPrimes" / rel).read_text(encoding="utf-8"):
            raise ValueError(f"Missing positive proof anchor {declaration}")
    return list(anchors)


def main() -> None:
    fib = fibonacci_table(4723)
    old_rows = read_old_rows()
    extension_rows = read_extension_rows()
    rows = old_rows + extension_rows
    if len(old_rows) != 408 or len(extension_rows) != 207 or len(rows) != 615:
        raise ValueError(f"Unexpected negative row counts: {len(old_rows)}, {len(extension_rows)}")

    bad_index_list = read_lean_list(GACHA / "PrimePowerPrefix.lean", "primePowerBadPrimeIndices")
    old_indices = [int(row["p"]) for row in old_rows]
    ext_indices = [int(row["p"]) for row in extension_rows]
    if old_indices != bad_index_list:
        raise ValueError("Prime-power prefix row indices disagree with primePowerBadPrimeIndices")
    all_bad = old_indices + ext_indices
    if len(set(all_bad)) != len(all_bad):
        raise ValueError("Duplicate index in negative prime-power rows")

    kind_counts: Counter[str] = Counter()
    gcd_counts: Counter[str] = Counter()
    for row in rows:
        p = int(row["p"])
        if not is_prime(p):
            raise ValueError(f"Negative row index {p} is not prime")
        category = verify_row(row, fib)
        kind_counts[str(row["kind"])] += 1
        gcd_counts[category] += 1

    positives = positive_indices()
    if len(positives) != 23 or len(set(positives)) != 23:
        raise ValueError(f"Expected 23 distinct accepted positive indices, got {len(positives)}")
    if any(p > 4723 for p in positives):
        raise ValueError("Positive list includes an index above 4723")
    positive_prime_indices = {p for p in positives if is_prime(p)}
    nonprime_exceptions = set(positives) - positive_prime_indices
    if nonprime_exceptions != {4}:
        raise ValueError(f"Unexpected nonprime index exception(s): {sorted(nonprime_exceptions)}")

    prime_indices = {p for p in range(2, 4724) if is_prime(p)}
    if set(all_bad) & positive_prime_indices:
        raise ValueError("Positive and negative prime-index lists overlap")
    if set(all_bad) | positive_prime_indices != prime_indices:
        missing = sorted(prime_indices - set(all_bad) - positive_prime_indices)
        extra = sorted((set(all_bad) | positive_prime_indices) - prime_indices)
        raise ValueError(f"Prime-index coverage mismatch; missing={missing}, extra={extra}")

    proof_anchors = verify_positive_proof_anchors()
    support_source = (GACHA / "PrimePowerExtension.lean").read_text(encoding="utf-8")
    support_anchor = "theorem primePowerFibSupportThrough4723"
    if support_anchor not in support_source:
        raise ValueError("Missing prime-power support theorem anchor")
    power_support = sorted(set(positives) | {6})
    if len(power_support) != 24:
        raise ValueError(f"Expected 24 prime-power support indices, got {len(power_support)}")

    print(f"Negative rows: {len(rows)} ({len(old_rows)} prefix + {len(extension_rows)} extension)")
    print("Rows by kind: " + ", ".join(f"{k}={kind_counts[k]}" for k in ("unit", "divisor", "fermat")))
    print("Gcd certificate splits: " + ", ".join(f"{k}={v}" for k, v in sorted(gcd_counts.items())))
    print(f"Prime-index coverage: {len(prime_indices)} indices through 4723; all partitioned into negative rows and accepted positive prime indices.")
    print(f"Accepted positive Fibonacci-prime index list ({len(positives)}; list data only): {positives}")
    print(f"Positive-value proof anchors present: {', '.join(proof_anchors)}")
    print(f"Prime-power support theorem anchor present: {support_anchor}")
    print(f"Prime-power support through 4723: {len(power_support)} indices, including the separate index 6.")
    print(f"Support index list: {power_support}")


if __name__ == "__main__":
    main()
