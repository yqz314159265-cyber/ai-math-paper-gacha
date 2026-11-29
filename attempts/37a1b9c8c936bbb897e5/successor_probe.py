"""Directly evaluate the Apéry reciprocal R_(p+1)(-2) and its polynomial reduction for all primes p <= 1000."""
from math import isqrt
import json

def primes(bound):
    return [p for p in range(2, bound + 1) if all(p % d for d in range(2, isqrt(p) + 1))]

def check(p):
    n = p + 1
    modulus = p * p
    a = b = 1
    value = 0
    row_mod_p = []
    for k in range(n + 1):
        coefficient = a * a * b
        # In descending order these are exactly the coefficients of the reciprocal.
        value = (-2 * value + coefficient) % modulus
        if coefficient % p:
            row_mod_p.append([n-k, coefficient % p])
        if k < n:
            a = a * (n-k) // (k+1)
            b = b * (n+k+1) // (k+1)
    expected = [[degree, c % p] for degree,c in [(n,1),(p,2),(1,2),(0,4)] if c % p]
    return {"p": p, "residue": value, "expected": (-18*p) % modulus,
            "sparse_mod_p": row_mod_p == expected, "valuation_one": value % p == 0 and value != 0}

def main():
    rows = [check(p) for p in primes(1000)]
    valid = [r for r in rows if r["p"] >= 5]
    assert all(r["residue"] == r["expected"] and r["sparse_mod_p"] and r["valuation_one"] for r in valid)
    print(json.dumps({"tested_primes":len(valid),"range":[valid[0]["p"], valid[-1]["p"]],
                      "exceptional_small_indices":rows[:2], "first_checks":valid[:10]},
                     ensure_ascii=False,indent=2))

if __name__ == "__main__":
    main()
