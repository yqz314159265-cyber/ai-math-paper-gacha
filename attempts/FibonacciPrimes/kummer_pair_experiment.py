"""Probe first-power Kummer filters on eligible prime pairs q = k*p +/- 1."""

import json
from pathlib import Path

from linear_experiment import fib_mod, primes_through


LIMIT = 100_000
SLOPES = range(2, 257, 2)
TEST_PRIMES = (3, 5, 7, 11, 13)
SIGNS = (-1, 1)


def sign_correct(q: int, sign: int) -> bool:
    """Use the same split/inert branch convention as the slope experiment."""
    if sign == -1:  # p divides q + 1
        return q % 5 in (2, 3)
    return q % 5 in (1, 4)  # p divides q - 1


def matrix_fib_mod(n: int, modulus: int) -> int:
    """Independent matrix-power check for F_n modulo modulus."""
    def multiply(left, right):
        return tuple(
            tuple((left[i][0] * right[0][j] + left[i][1] * right[1][j]) % modulus
                  for j in range(2))
            for i in range(2)
        )

    result = ((1, 0), (0, 1))
    base = ((1, 1), (1, 0))
    while n:
        if n & 1:
            result = multiply(result, base)
        base = multiply(base, base)
        n >>= 1
    return result[0][1]


def main() -> None:
    prime = primes_through(256 * LIMIT + 1)
    candidates = []
    for p in range(7, LIMIT + 1, 2):
        if not prime[p]:
            continue
        for k in SLOPES:
            for sign in SIGNS:
                q = k * p + sign
                if not prime[q] or not sign_correct(q, sign) or q % 4 != 1:
                    continue
                candidates.append({
                    "p": p,
                    "k": k,
                    "sign": sign,
                    "q": q,
                    "tests": {},
                    "actual_factor": fib_mod(p, q) == 0,
                })

    # Confirm every detected q | F_p with an independent modular matrix power.
    actual_factors = [row for row in candidates if row["actual_factor"]]
    for row in actual_factors:
        if matrix_fib_mod(row["p"], row["q"]) != 0:
            raise ArithmeticError(f"independent factor check failed: {row}")

    per_test = {}
    cumulative = []
    for ell in TEST_PRIMES:
        by_sign = {}
        for sign in SIGNS:
            eligible = [row for row in candidates
                        if row["sign"] == sign and row["k"] % ell == 0]
            passed = []
            actual = []
            for row in eligible:
                ok = fib_mod((row["k"] // ell) * row["p"], row["q"]) == 0
                row["tests"][ell] = ok
                if ok:
                    passed.append(row)
                if row["actual_factor"]:
                    actual.append(row)
                    if not ok:
                        raise ArithmeticError(
                            f"actual factor failed necessary ell={ell} test: {row}"
                        )
            by_sign[str(sign)] = {
                "eligible_pairs": len(eligible),
                "eligible_indices": len({row["p"] for row in eligible}),
                "test_passed_pairs": len(passed),
                "indices_with_passing_pair": len({row["p"] for row in passed}),
                "actual_factor_pairs": len(actual),
                "actual_factor_indices": len({row["p"] for row in actual}),
                "actual_factor_pairs_passing": sum(row["tests"][ell] for row in actual),
            }
        per_test[str(ell)] = by_sign

        survivors = [row for row in candidates
                     if all(row["tests"].get(prior, True)
                            for prior in TEST_PRIMES[:TEST_PRIMES.index(ell) + 1])]
        tested_survivors = [row for row in survivors if row["tests"]]
        cumulative.append({
            "after_ell": ell,
            "all_candidate_pairs": len(candidates),
            "cumulative_tests_applied": sum(len(row["tests"]) for row in candidates),
            "candidate_pairs_surviving": len(survivors),
            "prime_indices_with_surviving_pair": len({row["p"] for row in survivors}),
            "candidate_pairs_tested_at_least_once": sum(bool(row["tests"]) for row in candidates),
            "prime_indices_tested_at_least_once": len({row["p"] for row in candidates if row["tests"]}),
            "tested_pairs_surviving": len(tested_survivors),
            "tested_indices_with_surviving_pair": len({row["p"] for row in tested_survivors}),
            "actual_factor_pairs": len(actual_factors),
            "actual_factor_indices": len({row["p"] for row in actual_factors}),
            "actual_factor_pairs_surviving": sum(row in survivors for row in actual_factors),
            "actual_factor_indices_surviving": len({
                row["p"] for row in actual_factors if row in survivors
            }),
        })

    by_sign_summary = {}
    for sign in SIGNS:
        rows = [row for row in candidates if row["sign"] == sign]
        tested = [row for row in rows if row["tests"]]
        survivors = [row for row in rows if all(row["tests"].values())]
        by_sign_summary[str(sign)] = {
            "eligible_candidate_pairs": len(rows),
            "prime_indices_with_eligible_pair": len({row["p"] for row in rows}),
            "pairs_tested_at_least_once": len(tested),
            "indices_tested_at_least_once": len({row["p"] for row in tested}),
            "pairs_surviving_all_applicable_tests": len(survivors),
            "indices_with_surviving_pair": len({row["p"] for row in survivors}),
            "actual_factor_pairs": sum(row["actual_factor"] for row in rows),
            "actual_factor_indices": len({row["p"] for row in rows if row["actual_factor"]}),
            "actual_factor_pairs_surviving": sum(row["actual_factor"] for row in survivors),
            "actual_factor_indices_surviving": len({
                row["p"] for row in survivors if row["actual_factor"]
            }),
        }

    result = {
        "search": {
            "prime_indices": "7 <= p <= 100000",
            "slopes": "even k from 2 through 256",
            "candidate_q": "q = k*p + sign, sign in {-1,+1}, q prime",
            "eligibility": "sign-correct (5/q) branch and q congruent to 1 mod 4",
            "tests": "for each ell in {3,5,7,11,13} dividing k, test q | F_((k/ell)*p)",
            "actual_factor": "direct fast doubling check q | F_p, independently repeated by modular matrix exponentiation",
            "counting_unit": "pair counts include every (p,k,sign,q); index counts count each p once per category",
        },
        "eligible_candidate_pairs": len(candidates),
        "prime_indices_with_eligible_pair": len({row["p"] for row in candidates}),
        "eligible_candidate_pairs_by_sign": by_sign_summary,
        "per_ell_by_sign": per_test,
        "cumulative_after_each_ell": cumulative,
        "actual_factor_pairs": len(actual_factors),
        "actual_factor_indices": len({row["p"] for row in actual_factors}),
        "actual_factor_examples": [
            {key: row[key] for key in ("p", "k", "sign", "q")}
            for row in actual_factors[:20]
        ],
    }
    output = json.dumps(result, indent=2) + "\n"
    Path(__file__).with_name("kummer_pair_results.json").write_text(output, encoding="utf-8")
    print(json.dumps({
        "eligible_candidate_pairs": len(candidates),
        "actual_factor_pairs": len(actual_factors),
        "eligible_candidate_pairs_by_sign": by_sign_summary,
        "per_ell_by_sign": per_test,
        "cumulative_after_each_ell": cumulative,
    }, indent=2))


if __name__ == "__main__":
    main()
