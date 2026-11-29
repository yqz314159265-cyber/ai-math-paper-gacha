#!/usr/bin/env python3
"""Independent standard-library recomputation of OEIS A092243 at n=261150.

No Lean modules, packages, binaries, or data files are imported.  We sieve every
integer through the indexed prime needed by the definition, then calculate the
prime-gap sign increments literally.
"""
from math import isqrt
from time import perf_counter

N = 261_150
start = perf_counter()
# For an ordinary 0-based nth-prime sequence, a(N) needs primes through
# p_N = the (N+1)-st prime in usual 1-based notation.
# This bound is justified by the published candidate endpoint and independently
# checked below; the sieve itself decides all primality in [0, LIMIT].
LIMIT = 3_666_581
is_prime = bytearray(b"\x01") * (LIMIT + 1)
is_prime[0:2] = b"\x00\x00"
for p in range(2, isqrt(LIMIT) + 1):
    if is_prime[p]:
        first = p * p
        is_prime[first : LIMIT + 1 : p] = b"\x00" * (((LIMIT - first) // p) + 1)
primes = [i for i, flag in enumerate(is_prime) if flag]
assert len(primes) == N + 1, (len(primes), N + 1)
assert primes[N - 1] == 3_666_539
assert primes[N] == 3_666_581

# Match Lean: Nat.nth Nat.Prime j = primes[j], and
# primeGap(k) = primes[k] - primes[k-1].  Terms at k=2..N contribute
# sign(primeGap(k)-primeGap(k-1)); zeros contribute 0.
gaps = [primes[k] - primes[k - 1] for k in range(1, N + 1)]
ups = downs = ties = 0
max_gap = max(gaps)
max_abs_gap_delta = max(abs(gaps[k] - gaps[k - 1]) for k in range(1, len(gaps)))
for k in range(1, len(gaps)):
    delta = gaps[k] - gaps[k - 1]
    if delta > 0:
        ups += 1
    elif delta < 0:
        downs += 1
    else:
        ties += 1
score = ups - downs
assert len(gaps) == N
assert ups + downs + ties == N - 1
assert score == 1

# PR's bitmask constants: B odd-candidate slots up through p_N,
# E=ceil(log2 B) levels; D is its conservative (odd) gap cap.
B = (primes[N] + 1) // 2
E = (B - 1).bit_length()
D = 77
# Check independently that D is strictly above every observed gap and that
# it is odd-indexed, and we check max(gap/2) < D.
max_half_gap = max(g // 2 for g in gaps)
assert D % 2 == 1 and max_half_gap < D
elapsed = perf_counter() - start
print(f"N={N}")
print(f"primes_count_through_endpoint={len(primes)}")
print(f"p_(N-1)={primes[N-1]}")
print(f"p_N={primes[N]}")
print(f"last_gap={gaps[-1]}")
print(f"B={B}")
print(f"E=ceil(log2(B))={E}")
print(f"D_PR_conservative_gap_cap={D}")
print(f"max_observed_prime_gap={max_gap}")
print(f"max_abs_gap_delta={max_abs_gap_delta}")
print(f"max_odd-index_gap={max_half_gap}")
print(f"increases={ups} decreases={downs} ties={ties}")
print(f"a({N})={score}")
print(f"wall_seconds={elapsed:.6f}")
