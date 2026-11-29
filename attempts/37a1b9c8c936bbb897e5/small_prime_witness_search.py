#!/usr/bin/env python3
"""Bounded Apéry witness search; Python standard library only.

Searches 2 <= n <= 80 after excluding known parameter families and n=14.
It records reciprocal translation-Eisenstein primes <= 41, then Rabin
irreducibility mod primes <= 41 (normalizing the reciprocal leading term).
Coefficient arrays are low-to-high.
"""

from math import comb

NMAX = 80
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def is_prime_power(n):
    return len(prime_factors(n)) == 1


def in_scaled_family(n):
    for q in range(2, n + 2):
        if not is_prime(q):
            continue
        m = q - 1
        while m <= n:
            if m == n:
                return True
            m *= q
    return False


def ap_coeffs(n):
    return [comb(n, k) ** 2 * comb(n + k, k) for k in range(n + 1)]


def reciprocal_shift(n, shift=-2):
    """Coefficients of R_n(X+shift), low-to-high, via binomial expansion."""
    r = list(reversed(ap_coeffs(n)))
    return [sum(r[k] * comb(k, i) * shift ** (k - i)
                for k in range(i, n + 1)) for i in range(n + 1)]


def eisenstein_primes(n):
    c = reciprocal_shift(n)
    return [p for p in PRIMES
            if all(a % p == 0 for a in c[:-1])
            and c[-1] % p != 0
            and c[0] % (p * p) != 0]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] = (c[i] + x) % p
    for i, x in enumerate(b):
        c[i] = (c[i] + x) % p
    return trim(c)


def psub(a, b, p):
    return padd(a, [(-x) % p for x in b], p)


def pmul(a, b, p):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return trim(c)


def divrem(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    if not b:
        raise ZeroDivisionError
    inv = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        scale = a[-1] * inv % p
        shift = len(a) - len(b)
        for i, x in enumerate(b):
            a[i + shift] = (a[i + shift] - scale * x) % p
        trim(a)
    return a


def mulmod(a, b, f, p):
    return divrem(pmul(a, b, p), f, p)


def powmod(a, e, f, p):
    out = [1]
    while e:
        if e & 1:
            out = mulmod(out, a, f, p)
        a = mulmod(a, a, f, p)
        e >>= 1
    return out


def gcdpoly(a, b, p):
    while b:
        a, b = b, divrem(a, b, p)
    if a:
        inv = pow(a[-1], -1, p)
        a = [x * inv % p for x in a]
    return a


def rabin_certificate(n, p):
    f = [x % p for x in reversed(ap_coeffs(n))]
    if len(f) != n + 1 or f[-1] == 0:
        return None
    inv = pow(f[-1], -1, p)
    f = [x * inv % p for x in f]
    x = [0, 1]
    rems = {j: powmod(x, p**j, f, p) for j in (n // r for r in prime_factors(n))}
    main = powmod(x, p**n, f, p)
    gcds = {j: gcdpoly(f, psub(rems[j], x, p), p) for j in rems}
    if main != x or any(g != [1] for g in gcds.values()):
        return None
    return f, rems, main, gcds


def outside_known_families(n):
    return (n != 14 and n & (n - 1) != 0 and not is_prime_power(n)
            and not is_prime(n + 1) and not in_scaled_family(n))


def main():
    candidates = [n for n in range(2, NMAX + 1) if outside_known_families(n)]
    eisenstein = [(n, eisenstein_primes(n)) for n in candidates]
    eisenstein = [(n, ps) for n, ps in eisenstein if ps]
    rabin = []
    for n in candidates:
        if eisenstein_primes(n):
            continue
        for p in PRIMES:
            cert = rabin_certificate(n, p)
            if cert:
                rabin.append((n, p, cert))
                break

    print(f"bounded range: 2..{NMAX}")
    print(f"outside known families (including excluding n=14): {candidates}")
    print("translation by -2, Eisenstein witnesses, p<=41 (n, first p, constant, mod p^2):")
    for n, ps in eisenstein:
        p = ps[0]
        c = reciprocal_shift(n)
        print(f"  n={n}: p={p}, constant={c[0]}, constant_mod_p2={c[0] % (p*p)}, "
              f"constant_div_p={c[0] // p}, shifted_mod_p={ [x % p for x in c] }")
    print("Rabin witnesses where the fixed shift -2 has no Eisenstein prime <=41:")
    for n, p, (f, rems, main, gcds) in rabin:
        print(f"  n={n}, p={p}, reciprocal mod p={f}")
        print("    remainders=", rems, "main=", main, "gcds=", gcds)

    translated_witnesses = []
    for p in PRIMES:
        for shift in range(p):
            coefficients = reciprocal_shift(15, shift)
            if all(c % p == 0 for c in coefficients[:-1]) and coefficients[0] % (p*p):
                translated_witnesses.append((p, shift))
    print("n=15 Eisenstein pairs (p,shift), primes p<=41, 0<=shift<p:", translated_witnesses)


if __name__ == "__main__":
    main()
