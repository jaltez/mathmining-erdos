#!/usr/bin/env python3
"""
Exact integer sanity check for Erdős Problem #1057 (Carmichael numbers).

Independently checks:
1. Exact equivalence between the Formal Conjectures definition `IsCarmichael n`
   (composite n > 1 such that b^(n-1) ≡ 1 (mod n) for all 1 <= b < n with gcd(n, b) = 1)
   and Korselt's criterion (composite, squarefree, n > 1, and (p-1) | (n-1) for all primes p | n)
   for every integer 0 <= n <= 50_000.
2. Exact enumeration of Carmichael numbers up to 10^6 via Korselt's criterion (with exact
   factorization via smallest-prime-factor sieve), checked against the direct Fermat-base
   definition for all candidates and against known OEIS A002997 / A006931 values:
     C(10^3) = 1, C(10^4) = 7, C(10^5) = 16, C(10^6) = 43.
3. Positive controls (first 10 Carmichael numbers: 561, 1105, 1729, 2465, 2821, 6601,
   8911, 10585, 15841, 29341) and negative controls (0, 1, primes 2, 3, 563, non-Carmichael
   Fermat base-2 pseudoprime 341 = 11*31, non-squarefree 561^2, even composite 560).
4. Exact growth table of C(x) and log(C(x))/log(x) at powers of 10 up to 10^6.
"""

from __future__ import annotations

import json
import math
import pathlib
import sys


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def is_carmichael_korselt(n: int, spf: list[int]) -> bool:
    if n < 2 or spf[n] == n:
        return False
    m = n
    primes = []
    while m > 1:
        p = spf[m]
        m //= p
        if m % p == 0:
            return False  # not squarefree
        primes.append(p)
    if len(primes) < 2:
        return False
    return all((n - 1) % (p - 1) == 0 for p in primes)


def is_carmichael_definition(n: int, spf: list[int]) -> bool:
    """Literal Formal Conjectures definition: ¬Prime n ∧ 1 < n ∧ ∀ 1<=b<n, gcd(n,b)=1 → b^(n-1)≡1 (mod n)."""
    if n <= 1 or spf[n] == n:
        return False
    for b in range(1, n):
        if math.gcd(n, b) == 1:
            if pow(b, n - 1, n) != 1:
                return False
    return True


def main() -> int:
    limit = 1_000_000
    equiv_limit = 50_000
    spf = build_spf(limit)

    # 1. Exhaustive equivalence check up to equiv_limit
    mismatches = []
    for n in range(0, equiv_limit + 1):
        k = is_carmichael_korselt(n, spf)
        d = is_carmichael_definition(n, spf)
        if k != d:
            mismatches.append((n, k, d))
    assert not mismatches, f"Definition vs Korselt mismatch: {mismatches[:5]}"

    # 2. Exact enumeration up to 10^6 via Korselt, plus direct Fermat-definition confirmation
    #    of every found Carmichael number (and its immediate neighbors n-1, n+1).
    carmichaels = [n for n in range(2, limit + 1) if is_carmichael_korselt(n, spf)]
    for c in carmichaels:
        assert is_carmichael_definition(c, spf), f"Direct definition failed on {c}"
        assert not is_carmichael_definition(c - 1, spf), f"Unexpected neighbor {c - 1}"
        assert not is_carmichael_definition(c + 1, spf), f"Unexpected neighbor {c + 1}"

    expected_first_10 = [561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341]
    assert carmichaels[:10] == expected_first_10, f"First 10 mismatch: {carmichaels[:10]}"

    # 3. Positive and negative controls
    positive_controls = expected_first_10
    negative_controls = [0, 1, 2, 3, 4, 9, 15, 341, 560, 563, 1104, 1728, 314721]  # 314721 = 561^2
    for x in positive_controls:
        assert is_carmichael_korselt(x, spf) and is_carmichael_definition(x, spf)
    for x in negative_controls:
        assert not is_carmichael_korselt(x, spf)
        if x <= 100_000:
            assert not is_carmichael_definition(x, spf)
        else:
            # Verify 561^2 = 314721 fails directly at b = 2: 2^(n-1) mod n != 1
            assert math.gcd(x, 2) == 1 and pow(2, x - 1, x) != 1

    # 4. Exact counts at powers of 10 against OEIS A006931
    expected_counts = {
        10**3: 1,
        10**4: 7,
        10**5: 16,
        10**6: 43,
    }
    table = []
    for bound, exp_cnt in expected_counts.items():
        cnt = sum(1 for c in carmichaels if c <= bound)
        assert cnt == exp_cnt, f"C({bound})={cnt} != expected {exp_cnt}"
        ratio = math.log(cnt) / math.log(bound) if cnt > 0 else float("nan")
        table.append({
            "x": bound,
            "C_x": cnt,
            "log_C_over_log_x": round(ratio, 6),
        })

    out = {
        "status": "PASS",
        "equivalence_checked_up_to": equiv_limit,
        "enumeration_limit": limit,
        "first_10_carmichael_numbers": carmichaels[:10],
        "all_carmichael_up_to_1e6": carmichaels,
        "positive_controls_passed": True,
        "negative_controls_passed": True,
        "counts_by_power_of_10": table,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "sanity1057_output.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in out.items() if k != "all_carmichael_up_to_1e6"}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
