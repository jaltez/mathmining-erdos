#!/usr/bin/env python3
"""
Independent from-scratch verification checker for Erdős Problem #709 upper bound results.
Does NOT import or share any code with experiments/.

Verifies:
  1. Exact symbolic/rational dual-slope identities and Katz-Tao Lemma 3.4 / Corollary 3.5 recursion
     using exact fractions.Fraction arithmetic.
  2. Explicit slope set R_2 = {-9, -5, -3, -2, -1, 0, 1, 3} (span L = 13, beta = 12/7, theta = 5/12)
     and exact constant derivation C_2 = 2^(25/7) and block bound 13 * ceil(2^(25/12) * n^(5/12)).
  3. Independent Kuhn bipartite matching verification on concrete Erdős #709 instances (including
     tight instances with length < n*M and instances with n > 13 where greedy fails), plus exact
     integer-power verification of HasSD(R_2, 12/7, 2^(25/7)) on 96 structured finite sets G
     (zero floating-point tolerances).
  4. Positive controls (valid dual slope & valid matching accepted) and negative controls
     (corrupted dual slope, impossible {2,3} length-3 matching, and invalid SD exponent rejected).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib


def check_dual_slope_exact(r: Fraction, r0: Fraction, rstar: Fraction, s: Fraction, rp: Fraction) -> bool:
    """Verify independently that x*pi_r(g) + y*pi_{rp}(g') == s*pi_{rstar}(g) + pi_inf(g')
    holds identically for all (u, b, bp) with a = u - r0*b, ap = u - r0*bp and x, y != 0."""
    if r == r0 or r == rstar or r0 == rstar or s == 0:
        return False
    x = s * (rstar - r0) / (r - r0)
    y = s * (r - rstar) / (r - r0)
    if x == 0 or y == 0:
        return False
    # Test on 3 linearly independent basis vectors of (u, b, bp) in Q^3 -> exact identity on Q^3
    for u, b, bp in ((Fraction(1), Fraction(0), Fraction(0)),
                     (Fraction(0), Fraction(1), Fraction(0)),
                     (Fraction(0), Fraction(0), Fraction(1))):
        a = u - r0 * b
        ap = u - r0 * bp
        lhs = x * (a + r * b) + y * (ap + rp * bp)
        rhs = s * (a + rstar * b) + bp
        if lhs != rhs:
            return False
    return True


def check_sd_exact_pow2(
    G: list[tuple[Fraction, Fraction]],
    R: list[Fraction],
    beta: Fraction,
    log2_C: Fraction,
) -> bool:
    """Exact integer-power check (zero floats) of |G| <= 2^(log2_C) * (max_{r in R} |pi_r(G)|)^beta."""
    if not G:
        return True
    if len({b for _, b in G}) != len(G):
        return False
    max_proj = max(len({a + r * b for a, b in G}) for r in R)
    # Clear common denominator q of beta = p/q and log2_C = a/q so |G|^q <= 2^a * max_proj^p
    q = math.lcm(beta.denominator, log2_C.denominator)
    p = int(beta * q)
    a = int(log2_C * q)
    assert p >= 0 and a >= 0
    return (len(G) ** q) <= (2 ** a) * (max_proj ** p)


def independent_max_matching_size(A: list[int], start: int, length: int) -> int:
    """Independent Kuhn augmenting-path bipartite matching between A and window(start, length)."""
    lo, hi = start + 1, start + length
    adj: dict[int, list[int]] = {}
    for a in A:
        first = ((lo + a - 1) // a) * a
        adj[a] = list(range(first, hi + 1, a))
    match_r: dict[int, int] = {}

    def dfs(u: int, seen: set[int]) -> bool:
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match_r or dfs(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    res = 0
    for a in A:
        if dfs(a, set()):
            res += 1
    return res


def run_self_test() -> tuple[bool, dict]:
    # Positive control 1: valid dual slope for (r=0, r0=-3, r*=-1, s=1) -> rp = 0
    pos1 = check_dual_slope_exact(Fraction(0), Fraction(-3), Fraction(-1), Fraction(1), Fraction(0))
    # Positive control 2: A={2,3}, start=4, length=4 ({5,6,7,8}) has matching (2->8, 3->6)
    pos2 = independent_max_matching_size([2, 3], 4, 4) == 2

    # Negative control 1: corrupted dual slope rp = 1 instead of 0 MUST be rejected
    neg1 = not check_dual_slope_exact(Fraction(0), Fraction(-3), Fraction(-1), Fraction(1), Fraction(1))
    # Negative control 2: A={2,3}, start=4, length=3 ({5,6,7}) has NO matching of size 2
    neg2 = independent_max_matching_size([2, 3], 4, 3) < 2
    # Negative control 3: invalid SD exponent beta = 1/2 with C = 1 (log2_C = 0) MUST fail
    G_bad = [(Fraction(0), Fraction(b)) for b in range(1, 17)]
    neg3 = not check_sd_exact_pow2(G_bad, [Fraction(0), Fraction(1)], Fraction(1, 2), Fraction(0))

    ok = pos1 and pos2 and neg1 and neg2 and neg3
    return ok, {
        "positive_controls": {"dual_slope_valid": pos1, "matching_2_3_len4": pos2},
        "negative_controls": {
            "corrupted_dual_slope_rejected": neg1,
            "impossible_matching_2_3_len3_rejected": neg2,
            "false_sd_exponent_rejected": neg3,
        },
        "positive_control_passed": pos1 and pos2,
        "negative_controls_passed": neg1 and neg2 and neg3,
    }


def run_verify() -> tuple[bool, dict]:
    # 1. Verify exact slope step 0 -> 1 -> 2
    R0 = [Fraction(0), Fraction(1)]
    r0_1, rs_1, s_1 = Fraction(-3), Fraction(-1), Fraction(1)
    R1_set = set(R0) | {r0_1, rs_1}
    for r in R0:
        rp = r0_1 + (r - r0_1) / (s_1 * (r - rs_1))
        assert check_dual_slope_exact(r, r0_1, rs_1, s_1, rp), f"Step 1 failed for r={r}"
        R1_set.add(rp)
    R1 = sorted(R1_set)
    assert R1 == [Fraction(-3), Fraction(-1), Fraction(0), Fraction(1)], f"Unexpected R1={R1}"

    r0_2, rs_2, s_2 = Fraction(-5), Fraction(-2), Fraction(1, 2)
    R2_set = set(R1) | {r0_2, rs_2}
    for r in R1:
        rp = r0_2 + (r - r0_2) / (s_2 * (r - rs_2))
        assert check_dual_slope_exact(r, r0_2, rs_2, s_2, rp), f"Step 2 failed for r={r}"
        R2_set.add(rp)
    R2 = sorted(R2_set)
    expected_R2 = [Fraction(x) for x in (-9, -5, -3, -2, -1, 0, 1, 3)]
    assert R2 == expected_R2, f"Unexpected R2={R2}"

    # 2. Verify exact rational exponent recursion beta_{k+1} = (4*beta_k - 1)/(2*beta_k)
    beta = Fraction(2, 1)
    log2_C_num = Fraction(0, 1)
    exponents = []
    # Exact |R_0|=2, |R_1|=4, |R_2|=8; for k>=3, conservative upper bound |R_{k+1}| <= 2|R_k|+2
    r_card = 2
    for k in range(1, 9):
        beta_next = (4 * beta - 1) / (2 * beta)
        log2_C_next = (log2_C_num + r_card * (beta + 1)) / (2 * beta)
        theta_next = 1 - Fraction(1, 1) / beta_next
        exponents.append({
            "k": k,
            "beta": str(beta_next),
            "beta_float": float(beta_next),
            "theta": str(theta_next),
            "theta_float": float(theta_next),
            "log2_C_exact_or_ub": str(log2_C_next),
        })
        beta = beta_next
        log2_C_num = log2_C_next
        r_card = 4 if k == 1 else (8 if k == 2 else 2 * r_card + 2)

    assert exponents[0]["beta"] == "7/4" and exponents[0]["theta"] == "3/7"
    assert exponents[1]["beta"] == "12/7" and exponents[1]["theta"] == "5/12"
    assert exponents[1]["log2_C_exact_or_ub"] == "25/7"
    assert Fraction(5, 12) < Fraction(3, 7)
    assert abs(exponents[-1]["theta_float"] - (math.sqrt(2) - 1)) < 1e-6

    # 3. Independent recomputation of R_2 integer span & exact integer bound 2^(25/12) < 17/4
    assert all(r.denominator == 1 for r in R2)
    span_L2 = int(R2[-1] - R2[0]) + 1
    assert span_L2 == 13
    assert (2 ** 25) * (4 ** 12) < (17 ** 12)

    # 4. Independent Kuhn matching checks on concrete Erdős #709 instances,
    #    including tight lengths (3*M) and n=15 > 13 where greedy fails
    matching_checks = 0
    test_sets = [
        ([2, 3], 2),
        ([2, 3, 4], 2),
        ([2, 3, 4, 5], 3),
        ([6, 8, 9, 10, 12], 3),
        (list(range(2, 17)), 4),       # n = 15, M = 16, test at 4*M < 15*M
        (list(range(10, 26)), 4),      # n = 16, M = 25, test at 4*M < 16*M
    ]
    for A, mult in test_sets:
        n = len(A)
        M = max(A)
        for start in (0, 1, 4, 7, 11, 29, 59):
            assert independent_max_matching_size(A, start, mult * M) == n
            matching_checks += 1

    # 5. Exact integer-power verification of HasSD(R_2, 12/7, 2^(25/7)) on 96 structured finite sets G
    sd_checks = 0
    for m in range(1, 25):
        Gs = [
            [(Fraction(0), Fraction(b)) for b in range(1, m + 1)],
            [(Fraction(b * b), Fraction(b)) for b in range(1, m + 1)],
            [(Fraction((7 * b) % max(1, m // 2)), Fraction(b)) for b in range(1, m + 1)],
            [(Fraction(100 - (100 % b)), Fraction(b)) for b in range(2, m + 2)],
        ]
        for G in Gs:
            assert check_sd_exact_pow2(G, R2, Fraction(12, 7), Fraction(25, 7))
            sd_checks += 1

    return True, {
        "R1": [str(r) for r in R1],
        "R2": [str(r) for r in R2],
        "span_L2": span_L2,
        "exponents": exponents[:5],
        "exact_bound_k2": "f(n) <= 13 * ceil(2^(25/12) * n^(5/12)) <= 56 * n^(5/12) + 13",
        "matching_checks": matching_checks,
        "sd_checks": sd_checks,
        "sd_check_mode": "exact_integer_powers",
        "independent_recomputation": True,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent checker for Erdős #709 upper bound")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()

    if not args.self_test and not args.verify:
        args.self_test = True
        args.verify = True

    st_ok, st_info = run_self_test()
    if args.self_test and not st_ok:
        print(json.dumps({"verdict": "rejected", "stage": "self_test", **st_info}, indent=2))
        return 1

    if not args.verify:
        print(json.dumps({"verdict": "self_test_ok", **st_info}, indent=2))
        return 0

    ver_ok, ver_info = run_verify()
    report = {
        "verdict": "accepted" if (st_ok and ver_ok) else "rejected",
        "positive_control_passed": st_info["positive_control_passed"],
        "negative_controls_passed": st_info["negative_controls_passed"],
        "independent_recomputation": ver_info["independent_recomputation"],
        "self_test": st_info,
        "verify": ver_info,
    }
    rep_path = pathlib.Path(__file__).resolve().parent / "report.json"
    rep_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0 if report["verdict"] == "accepted" else 1


if __name__ == "__main__":
    raise SystemExit(main())
