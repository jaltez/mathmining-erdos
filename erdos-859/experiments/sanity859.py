#!/usr/bin/env python3
"""Exact finite sanity checks for the Erdős #859 counterexample.

For t >= 1, DivisorSumSet(t) is the set of positive integers n having a subset
of distinct positive divisors summing to t.  We compute its natural density d_t
in three independent exact ways for small t:

  A. Enumerate residues modulo lcm(1..t).  Membership in DivisorSumSet(t)
     depends only on which divisors d <= t divide n, hence only on n mod L.
  B. Prime-exponent product law.  For each prime p <= t cap the exponent at
     E_p = floor(log_p t).  The p-adic valuation classes are independent, with
     P(v_p = e) = (p-1)/p^(e+1) for e < E_p and P(v_p >= E_p) = 1/p^E_p.
  C. Direct enumeration n = 1..t! (the period t! used in the proof).

It also verifies the exact rational values, the trivial bounds
1/t! <= d_t <= 1, the analytic constants delta = 1 - (1+log log 2)/log 2 and
lambda* = 1/log 2, and positive/negative controls on the subset-sum predicate.

Pure Python standard library, exact Fraction arithmetic.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from itertools import product
from pathlib import Path


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def representable(divisors: list[int], target: int) -> bool:
    """Exact subset-sum predicate via a bitset over integer bit positions."""
    mask = 1  # bit 0: empty sum
    for d in divisors:
        if 0 < d <= target:
            mask |= mask << d
    return bool((mask >> target) & 1)


def density_method_a(t: int) -> Fraction:
    """Brute force residues modulo L = lcm(1..t)."""
    L = 1
    for i in range(1, t + 1):
        L = lcm(L, i)
    count = 0
    for r in range(1, L + 1):
        divs = [d for d in range(1, t + 1) if r % d == 0]
        if representable(divs, t):
            count += 1
    return Fraction(count, L)


def primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    if n >= 0:
        sieve[0] = False
    if n >= 1:
        sieve[1] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            for q in range(p * p, n + 1, p):
                sieve[q] = False
    return [p for p in range(2, n + 1) if sieve[p]]


def density_method_b(t: int) -> Fraction:
    """Exact product law over capped prime valuations."""
    primes = primes_up_to(t)
    caps = []
    for p in primes:
        e = 0
        power = p
        while power <= t:
            e += 1
            power *= p
        caps.append(e)
    if not primes:
        # t = 1: no primes, all integers are divisible by 1
        return Fraction(1, 1) if representable([1], 1) else Fraction(0, 1)

    # Probability distribution for each capped valuation in {0,...,E_p}
    # where the last value means ">= E_p".
    laws = []
    for p, E in zip(primes, caps):
        vals = []
        for e in range(E):
            vals.append(Fraction(p - 1, p ** (e + 1)))
        vals.append(Fraction(1, p**E))
        assert sum(vals) == 1
        laws.append(vals)

    answer = Fraction(0, 1)
    for exps in product(*(range(E + 1) for E in caps)):
        prob = Fraction(1, 1)
        for law, e in zip(laws, exps):
            prob *= law[e]
        divs = []
        for d in range(1, t + 1):
            x = d
            ok = True
            for p, e in zip(primes, exps):
                v = 0
                while x % p == 0:
                    x //= p
                    v += 1
                if v > e:
                    ok = False
                    break
            if ok and x == 1:
                divs.append(d)
        if representable(divs, t):
            answer += prob
    return answer


def density_method_c_direct(t: int) -> Fraction:
    """Direct count over one full period n = 1..t!."""
    period = math.factorial(t)
    count = 0
    for n in range(1, period + 1):
        divs = [d for d in range(1, t + 1) if n % d == 0]
        if representable(divs, t):
            count += 1
    return Fraction(count, period)


def main() -> None:
    # Analytic constants from Theorem 1.1 / equation (1.2) of Kruer--Kohlmeyer.
    delta = 1.0 - (1.0 + math.log(math.log(2.0))) / math.log(2.0)
    lambda_star = 1.0 / math.log(2.0)
    assert 0.0 < delta < 1.0
    assert 1.0 < lambda_star < 2.0
    assert abs(lambda_star * math.log(2.0) - 1.0) < 1e-12

    # Exact densities d_t for t = 1..30 (method B), with method A cross-check
    # up to t = 14 and direct factorial-period count up to t = 8.
    densities = {t: density_method_b(t) for t in range(1, 31)}
    method_a = {t: density_method_a(t) for t in range(1, 15)}
    methods_agree = all(method_a[t] == densities[t] for t in method_a)

    method_c = {t: density_method_c_direct(t) for t in range(1, 9)}
    direct_matches = all(method_c[t] == densities[t] for t in method_c)

    # Trivial rigorous bounds 1/t! <= d_t <= 1.
    bounds_ok = all(
        Fraction(1, math.factorial(t)) <= densities[t] <= Fraction(1, 1)
        for t in densities
    )

    # Lock in the first few exact rational values computed above.
    expected_small = {
        1: Fraction(1, 1),
        2: Fraction(1, 2),
        3: Fraction(2, 3),
        4: Fraction(1, 2),
        5: Fraction(7, 15),
        6: Fraction(7, 15),
        7: Fraction(16, 35),
        8: Fraction(3, 7),
        9: Fraction(17, 45),
        10: Fraction(2, 5),
    }
    expected_small_ok = all(densities[t] == v for t, v in expected_small.items())

    # Positive controls: t=1 is represented using divisor 1 for every n;
    # {1,2,4} represents 7 via 1+2+4.
    pos_control_ok = (
        representable([1], 1)
        and representable([1, 2, 4], 7)
        and densities[1] == 1
    )

    # Negative controls: an empty divisor set cannot represent 1; {2,3} cannot
    # represent 1. Also actually recompute a mutated residue rule that omits
    # divisor 1; it gives density 0 for t=1, conflicting with the true value 1.
    def density_method_a_t1_without_divisor_one() -> Fraction:
        L = 1  # lcm(1) = 1 for t = 1
        count = 0
        for r in range(1, L + 1):
            divs = [d for d in range(1, 2) if d != 1 and r % d == 0]
            if representable(divs, 1):
                count += 1
        return Fraction(count, L)

    mutated_t1 = density_method_a_t1_without_divisor_one()
    neg_control_ok = (
        (not representable([], 1))
        and (not representable([2, 3], 1))
        and mutated_t1 == 0
        and mutated_t1 != densities[1]
    )

    out = {
        "delta": delta,
        "lambda_star": lambda_star,
        "delta_between_0_and_1": 0.0 < delta < 1.0,
        "lambda_star_between_1_and_2": 1.0 < lambda_star < 2.0,
        "densities_exact": {str(t): str(v) for t, v in densities.items()},
        "densities_float": {str(t): float(v) for t, v in densities.items()},
        "method_a_t_range": "1..14",
        "method_b_t_range": "1..30",
        "method_c_direct_period_t_range": "1..8",
        "methods_a_b_agree": methods_agree,
        "direct_factorial_period_matches": direct_matches,
        "bounds_1_over_t_factorial_to_1_hold": bounds_ok,
        "expected_small_values_match": expected_small_ok,
        "positive_control_passed": pos_control_ok,
        "negative_control_passed": neg_control_ok,
        "verdict": "accepted"
        if all(
            [
                methods_agree,
                direct_matches,
                bounds_ok,
                expected_small_ok,
                pos_control_ok,
                neg_control_ok,
            ]
        )
        else "rejected",
    }

    assert out["verdict"] == "accepted"
    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
