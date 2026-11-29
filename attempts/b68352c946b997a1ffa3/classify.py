from math import gcd

# Deterministic Miller-Rabin basis set for every integer below 2^64.
MR64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
LIMIT64 = 1 << 64


def prime64(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR64_BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pow2(k: int) -> bool:
    return k > 0 and (k & (k - 1)) == 0


def trial_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def run(N=20):
    candidates = {(a,b): 2**a * 3**b + 1 for a in range(N+1) for b in range(N+1)}
    assert max(candidates.values()) < LIMIT64
    for (a, b), n in candidates.items():
        if a <= 10 and b <= 10:
            assert prime64(n) == trial_prime(n), (a, b, n)
    primes = [(a,b,n) for (a,b),n in candidates.items() if prime64(n)]
    bad = [(a,b,n,gcd(a,b)) for a,b,n in primes if (a,b)!=(0,0) and not pow2(gcd(a,b))]
    assert not bad, bad
    interior = [(a,b,n) for a,b,n in primes if a>0 and b>0]
    edge_a0 = [(a,b,n) for a,b,n in primes if a==0]
    edge_b0 = [(a,b,n) for a,b,n in primes if b==0]
    print(f'box: 0 <= a,b <= {N}; tested {len(candidates)} candidates')
    print(f'max candidate = {max(candidates.values())} < 2^64 = {LIMIT64}')
    print(f'prime candidates: {len(primes)}')
    print(f'interior (a,b>0): {len(interior)}; (a,b): {[(a,b) for a,b,_ in interior]}')
    print(f'a=0 edge: {[(a,b,n) for a,b,n in edge_a0]}')
    print(f'b=0 edge: {[(a,b,n) for a,b,n in edge_b0]}')
    print('all tested prime candidates except (0,0) have gcd(a,b) a power of 2')
    print('PASS: deterministic Miller-Rabin classification over the stated 64-bit box')
    print('PASS: direct trial-division cross-check on 0 <= a,b <= 10')

if __name__ == '__main__':
    run()
