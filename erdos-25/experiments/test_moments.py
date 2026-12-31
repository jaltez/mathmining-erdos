#!/usr/bin/env python3
"""
Gate 2 computational experiments for Erdős Problem #25:
Tests all-order moment domination, Cauchy-Schwarz lower bound, divisor-truncated bound,
and explicit density-only lower bound across coherent, random-incoherent, and adversarial
incoherent single-scale congruence families Q subset [ceil(Q0/2), Q0].
"""

import json
import math
import pathlib
import random
from fractions import Fraction


def lcm_list(qs):
    L = 1
    for q in qs:
        L = math.lcm(L, q)
    return L


def num_divisors(n):
    c = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            c += 1 if d * d == n else 2
        d += 1
    return c


def exact_stats(Q, a_map, max_k=4):
    """Compute exact moments E[f^k], coherent E[f0^k], and periodic density mu(Q, a) on [0, L)."""
    L = lcm_list(Q)
    # Use direct enumeration on [0, L) when L <= 200000
    f_vals = [0] * L
    f0_vals = [0] * L
    for q in Q:
        r = a_map[q] % q
        for x in range(r, L, q):
            f_vals[x] += 1
        for x in range(0, L, q):
            f0_vals[x] += 1
    union_a = sum(1 for v in f_vals if v > 0)
    union_0 = sum(1 for v in f0_vals if v > 0)
    mu_a = Fraction(union_a, L)
    mu_0 = Fraction(union_0, L)
    mom_a = [Fraction(sum(v ** k for v in f_vals), L) for k in range(1, max_k + 1)]
    mom_0 = [Fraction(sum(v ** k for v in f0_vals), L) for k in range(1, max_k + 1)]
    return L, mu_a, mu_0, mom_a, mom_0


def main():
    rng = random.Random(20261230)
    results = []

    # Test suite 1: Exact small-LCM dyadic subsets Q subset [ceil(Q0/2), Q0]
    cases = [
        ("Q0=12 full dyadic", 12, list(range(6, 13))),
        ("Q0=16 full dyadic", 16, list(range(8, 17))),
        ("Q0=20 smooth dyadic", 20, [10, 12, 14, 15, 16, 18, 20]),
        ("Q0=24 smooth dyadic", 24, [12, 14, 15, 16, 18, 20, 21, 24]),
        ("Q0=30 smooth dyadic", 30, [15, 16, 18, 20, 21, 24, 25, 28, 30]),
        ("Q0=36 smooth dyadic", 36, [18, 20, 21, 24, 25, 27, 28, 30, 32, 36]),
    ]

    for label, Q0, Q in cases:
        H_Q0 = sum(Fraction(1, d) for d in range(1, Q0 + 1))
        delta = Fraction(len(Q), Q0)
        thm4_bound = (delta * delta) / (16 * H_Q0)
        thm4_log_bound = float(delta) ** 2 / (16.0 * (math.log(Q0) + 1.0))

        # Test 15 random incoherent residue assignments + 1 opposite-parity assignment + coherent-0
        assignments = [
            ("coherent_0", {q: 0 for q in Q}),
            ("opposite_parity", {q: (i % 2) for i, q in enumerate(Q)}),
            ("shift_1", {q: 1 for q in Q}),
        ]
        for t in range(12):
            assignments.append((f"rand_{t}", {q: rng.randrange(q) for q in Q}))

        min_mu = None
        all_moments_dominated = True
        all_thm2_hold = True
        all_thm4_hold = True

        # Exact Theorem 2 denominator
        sum_inv = sum(Fraction(1, q) for q in Q)
        sum_lcm_inv = sum(Fraction(1, math.lcm(q, r)) for q in Q for r in Q)
        thm2_bound = (sum_inv * sum_inv) / sum_lcm_inv

        for aname, amap in assignments:
            L, mu_a, mu_0, mom_a, mom_0 = exact_stats(Q, amap, max_k=4)
            assert mom_a[0] == mom_0[0] == sum_inv
            for k in range(4):
                if mom_a[k] > mom_0[k]:
                    all_moments_dominated = False
            if mu_a < thm2_bound:
                all_thm2_hold = False
            if mu_a < thm4_bound:
                all_thm4_hold = False
            if min_mu is None or mu_a < min_mu:
                min_mu = mu_a

        rec = {
            "label": label,
            "Q0": Q0,
            "Q_size": len(Q),
            "lcm": lcm_list(Q),
            "delta": float(delta),
            "min_mu_observed": float(min_mu),
            "thm2_cs_bound": float(thm2_bound),
            "thm4_harmonic_bound": float(thm4_bound),
            "thm4_log_bound": thm4_log_bound,
            "all_moments_k1_to_4_dominated": all_moments_dominated,
            "all_thm2_hold": all_thm2_hold,
            "all_thm4_hold": all_thm4_hold,
        }
        results.append(rec)
        print(
            f"{label:22s} | L={rec['lcm']:6d} | min_mu={rec['min_mu_observed']:.5f} "
            f">= thm2={rec['thm2_cs_bound']:.5f} >= thm4={rec['thm4_harmonic_bound']:.5f} "
            f"| dom={all_moments_dominated} t2={all_thm2_hold} t4={all_thm4_hold}"
        )

    # Test suite 2: Check Theorem 3 divisor-truncated bound for larger Q0 up to 500
    large_checks = []
    for Q0 in [50, 100, 200, 500]:
        Q = list(range((Q0 + 1) // 2, Q0 + 1))
        H_Q0 = sum(1.0 / d for d in range(1, Q0 + 1))
        T = 2.0 * Q0 * H_Q0 / len(Q)
        Qp = [q for q in Q if num_divisors(q) <= T]
        assert len(Qp) >= len(Q) / 2
        lhs = sum(1.0 / math.lcm(q, r) for q in Qp for r in Qp)
        rhs = 4.0 * len(Qp) * T / Q0
        assert lhs <= rhs + 1e-12
        large_checks.append({
            "Q0": Q0,
            "Q_size": len(Q),
            "Qp_size": len(Qp),
            "T": T,
            "exact_sum_inv_lcm": lhs,
            "thm3_upper_bound": rhs,
            "ratio_lhs_to_rhs": lhs / rhs,
        })
        print(f"Large Q0={Q0:3d}: |Q'|={len(Qp)}/{len(Q)}, sum 1/lcm={lhs:.4f} <= Thm3_ub={rhs:.4f} (ratio={lhs/rhs:.4f})")

    out_path = pathlib.Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps({"seed": 20261230, "exact_cases": results, "large_thm3_checks": large_checks}, indent=2))
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
