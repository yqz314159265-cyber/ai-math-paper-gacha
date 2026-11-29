#!/usr/bin/env python3
"""Independent standard-library recomputation of two A092243 score values."""

from math import isqrt

TARGETS = (261_150, 500_000)
LIMIT = 7_500_000

is_prime = bytearray(b"\x01") * (LIMIT + 1)
is_prime[0:2] = b"\x00\x00"
for p in range(2, isqrt(LIMIT) + 1):
    if is_prime[p]:
        first = p * p
        is_prime[first : LIMIT + 1 : p] = b"\x00" * (
            ((LIMIT - first) // p) + 1
        )
primes = [n for n, flag in enumerate(is_prime) if flag]
assert len(primes) > max(TARGETS)


def parameters(n):
    # This matches the 0-based `Nat.nth Nat.Prime n` endpoint.
    endpoint = primes[n]
    gaps = [primes[i] - primes[i - 1] for i in range(1, n + 1)]
    full_ups = full_downs = ties = 0
    for i in range(1, len(gaps)):
        if gaps[i] > gaps[i - 1]:
            full_ups += 1
        elif gaps[i] < gaps[i - 1]:
            full_downs += 1
        else:
            ties += 1

    B = (endpoint + 1) // 2
    E = (B - 1).bit_length()
    max_gap = max(gaps)
    max_half_gap = max(g // 2 for g in gaps)
    D = max_half_gap + 1
    if D % 2 == 0:
        D += 1  # choose an odd conservative cap strictly above every half-gap

    kMax = 0
    while (2 * kMax + 3) ** 2 < 2 * B:
        kMax += 1
    dep = (kMax - 1).bit_length()

    # Small-prime sieve mask covers every trial divisor used by the main sieve.
    smBits = kMax + 1
    smKMax = 0
    while (2 * smKMax + 3) ** 2 < 2 * smBits:
        smKMax += 1
    smDep = (smKMax - 1).bit_length()

    # Reproduce gapGo's mask anchor and event predicate. Its mask P has a bit
    # for each odd prime p_i (1 <= i <= n) at coordinate (p_i-1)/2, so p_0=2
    # is excluded. Starting from d=1, gapGo scans all half-gap distances up
    # through D. An increase/decrease bit is set at middle coordinate j when
    # the predecessor and successor are both consecutive set bits of P.
    P = {(primes[i] - 1) // 2 for i in range(1, n + 1)}
    assert len(P) == n
    P_ordered = sorted(P)
    inc_bits = set()
    dec_bits = set()
    for ix in range(1, len(P_ordered) - 1):
        j = P_ordered[ix]
        d1 = j - P_ordered[ix - 1]
        d2 = P_ordered[ix + 1] - j
        # Adjacent entries in P_ordered are exactly the source's `NextBit`
        # predicate (both endpoints set, and no set bit strictly between).
        if d1 <= D and d2 <= D:
            if d1 < d2:
                inc_bits.add(j)
            elif d2 < d1:
                dec_bits.add(j)

    bitmask_up = len(inc_bits)
    bitmask_down = len(dec_bits)
    assert bitmask_up + bitmask_down + ties == n - 2
    # The excluded initial 2 -> 3 -> 5 transition has gaps 1 and 2.
    assert gaps[1] > gaps[0]
    assert full_ups == bitmask_up + 1
    assert full_downs == bitmask_down
    assert full_ups + full_downs + ties == n - 1
    score = 1 + bitmask_up - bitmask_down
    assert score == full_ups - full_downs

    result = {
        "n": n,
        "endpoint_prime": endpoint,
        "previous_prime": primes[n - 1],
        "B": B,
        "E": E,
        "D": D,
        "kMax": kMax,
        "dep": dep,
        "smBits": smBits,
        "smDep": smDep,
        "smKMax": smKMax,
        "max_gap": max_gap,
        "max_half_gap": max_half_gap,
        "full_increases": full_ups,
        "full_decreases": full_downs,
        "bitmask_up": bitmask_up,
        "bitmask_down": bitmask_down,
        "ties": ties,
        "score": score,
    }
    assert B < 2**22
    assert B <= 2**E
    assert kMax <= 2**dep
    assert 2 * B <= (2 * kMax + 3) ** 2
    assert smKMax <= 2**smDep
    assert 2 * smBits <= (2 * smKMax + 3) ** 2
    assert D > max_half_gap and D % 2 == 1
    return result


for target in TARGETS:
    print(parameters(target))
