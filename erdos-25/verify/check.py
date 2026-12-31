#!/usr/bin/env python3
"""
Independent from-scratch verification checker for Erdős Problem #25
(Incoherent Moment Domination & Explicit Non-Asymptotic Single-Scale Footprint Lower Bounds).

Does NOT import or share any code with experiments/.

Verification methodology:
  - Uses exact rational arithmetic (fractions.Fraction) throughout (zero floating-point tolerances
    for all algebraic/rational theorems).
  - Independent recomputation via TWO distinct methods:
      Method A: Direct enumeration over one exact period x in {0, ..., lcm(Q) - 1}.
      Method B: Purely arithmetic Chinese Remainder Theorem (CRT) intersection summation over Q^k
                (for k = 1, 2, 3) and Euler totient divisor identity sum gcd(q,r) = sum phi(d) c(d)^2.
  - Verifies Theorems 1, 2, 3, 4 (harmonic & log), and 5 (delayed-sieve pointwise bridge) across
    coherent, verified pairwise-incoherent (including negative residues), and greedy-min-footprint
    dyadic families, plus exact-Fraction recomputation of the Theorem 3 sums/bounds (all 4 large
    rows) and Theorem 4 bounds (all 6 exact rows) in experiments/results.json.
  - Includes explicit positive controls and negative controls (--self-test).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib


def lcm_list(nums: list[int]) -> int:
    acc = 1
    for x in nums:
        acc = math.lcm(acc, x)
    return acc


def num_divisors(n: int) -> int:
    cnt = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            cnt += 1 if d * d == n else 2
        d += 1
    return cnt


def euler_phi(n: int) -> int:
    res = n
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            res -= res // p
        p += 1
    if m > 1:
        res -= res // m
    return res


def is_pairwise_coherent(Q: list[int], residues: dict[int, int]) -> bool:
    """Return True iff a(q) == a(r) (mod gcd(q, r)) for all q, r in Q."""
    for i, q in enumerate(Q):
        for r in Q[i + 1 :]:
            g = math.gcd(q, r)
            if (residues[q] - residues[r]) % g != 0:
                return False
    return True


def has_noncoprime_pair(Q: list[int]) -> bool:
    for i, q in enumerate(Q):
        for r in Q[i + 1 :]:
            if math.gcd(q, r) > 1:
                return True
    return False


def crt_intersect_pair(r1: int, m1: int, r2: int, m2: int) -> tuple[int, int] | None:
    """Solve x == r1 (mod m1) and x == r2 (mod m2). Returns (r, lcm(m1, m2)) or None."""
    g = math.gcd(m1, m2)
    if (r2 - r1) % g != 0:
        return None
    m1_g = m1 // g
    m2_g = m2 // g
    rhs = ((r2 - r1) // g) % m2_g
    inv = pow(m1_g % m2_g, -1, m2_g) if m2_g > 1 else 0
    k = (rhs * inv) % m2_g
    L = m1 * m2_g
    r = (r1 + m1 * k) % L
    return r, L


def crt_density_tuple(qs: list[int], residues: dict[int, int]) -> Fraction:
    """Exact density of {x : forall q in qs, x == residues[q] (mod q)} via iterated CRT."""
    if not qs:
        return Fraction(1, 1)
    cur_r = residues[qs[0]] % qs[0]
    cur_m = qs[0]
    for q in qs[1:]:
        nxt = crt_intersect_pair(cur_r, cur_m, residues[q] % q, q)
        if nxt is None:
            return Fraction(0, 1)
        cur_r, cur_m = nxt
    return Fraction(1, cur_m)


def direct_period_stats(Q: list[int], residues: dict[int, int], max_k: int = 4) -> tuple[Fraction, list[Fraction]]:
    """Method A: Direct enumeration over [0, lcm(Q)). Returns (mu(Q, a), [M_1, ..., M_{max_k}])."""
    L = lcm_list(Q)
    covered = 0
    moment_sums = [0] * max_k
    q_mod = [(q, residues[q] % q) for q in Q]
    for x in range(L):
        f = 0
        for q, r in q_mod:
            if x % q == r:
                f += 1
        if f > 0:
            covered += 1
            pw = f
            for idx in range(max_k):
                moment_sums[idx] += pw
                pw *= f
    mu = Fraction(covered, L)
    moments = [Fraction(s, L) for s in moment_sums]
    return mu, moments


def crt_moments_exact(Q: list[int], residues: dict[int, int], max_k: int = 3) -> list[Fraction]:
    """Method B: Independent exact computation of moments k=1..max_k via iterated CRT."""
    res: list[Fraction] = []
    m1 = sum((crt_density_tuple([q], residues) for q in Q), Fraction(0, 1))
    res.append(m1)
    if max_k >= 2:
        m2 = Fraction(0, 1)
        for q1 in Q:
            for q2 in Q:
                m2 += crt_density_tuple([q1, q2], residues)
        res.append(m2)
    if max_k >= 3:
        m3 = Fraction(0, 1)
        for q1 in Q:
            for q2 in Q:
                p12 = crt_intersect_pair(residues[q1] % q1, q1, residues[q2] % q2, q2)
                if p12 is None:
                    continue
                r12, m12 = p12
                for q3 in Q:
                    p123 = crt_intersect_pair(r12, m12, residues[q3] % q3, q3)
                    if p123 is not None:
                        m3 += Fraction(1, p123[1])
        res.append(m3)
    return res


def validate_dyadic(Q: list[int], Q0: int) -> bool:
    if Q0 < 1 or not Q or len(set(Q)) != len(Q):
        return False
    return all(q > 0 and Q0 <= 2 * q and q <= Q0 for q in Q)


def validate_divisor_bound(Qp: list[int], T: Fraction) -> bool:
    return T > 0 and all(Fraction(num_divisors(q), 1) <= T for q in Qp)


def check_moment_domination(Q: list[int], residues: dict[int, int], max_k: int = 3) -> bool:
    zeros = {q: 0 for q in Q}
    m_a = crt_moments_exact(Q, residues, max_k=max_k)
    m_0 = crt_moments_exact(Q, zeros, max_k=max_k)
    if m_a[0] != m_0[0]:
        return False
    return all(a <= z for a, z in zip(m_a, m_0))


def check_delayed_sieve_bridge(Q: list[int], residues: dict[int, int], x: int, claimed_in_del: bool) -> bool:
    """Verify exact membership in complement of delayedSiftedSet(Q, a): exists q in Q, q <= x and x == a(q) mod q."""
    actual = any((q <= x and (x - residues[q]) % q == 0) for q in Q)
    return actual == claimed_in_del


def harmonic_exact(n: int) -> Fraction:
    return sum((Fraction(1, d) for d in range(1, n + 1)), Fraction(0, 1))


def run_self_test() -> tuple[bool, dict]:
    # Positive control 1: Incoherent dyadic Q={4,6,8}, Q0=8 with negative residue passes all checks
    Q_pos = [4, 6, 8]
    a_pos = {4: -4, 6: -5, 8: 2}  # mod (4,6,8) -> (0, 1, 2), genuinely incoherent
    pos_dyadic = validate_dyadic(Q_pos, 8) and (not is_pairwise_coherent(Q_pos, a_pos))
    mu_pos, dir_m = direct_period_stats(Q_pos, a_pos, max_k=3)
    crt_m = crt_moments_exact(Q_pos, a_pos, max_k=3)
    pos_recomp = (dir_m == crt_m)
    pos_dom = check_moment_domination(Q_pos, a_pos, max_k=3)
    delta_pos = Fraction(len(Q_pos), 8)
    H8 = harmonic_exact(8)
    pos_thm4 = mu_pos >= (delta_pos * delta_pos) / (16 * H8)
    pos_bridge = check_delayed_sieve_bridge(Q_pos, a_pos, 8, True) and check_delayed_sieve_bridge(Q_pos, a_pos, 2, False)

    # Negative control 1: Reversed moment domination M_2(Q, 0) <= M_2(Q, a) MUST fail on incoherent {4, 6}
    Q_incoh = [4, 6]
    a_incoh = {4: 0, 6: 1}
    z_incoh = {4: 0, 6: 0}
    m_incoh = crt_moments_exact(Q_incoh, a_incoh, max_k=2)
    m_zero = crt_moments_exact(Q_incoh, z_incoh, max_k=2)
    neg_reversed_dom_rejected = not (m_zero[1] <= m_incoh[1])

    # Negative control 2: Non-dyadic set Q={1, 6} for Q0=6 (2*1 < 6) MUST be rejected
    neg_non_dyadic_rejected = not validate_dyadic([1, 6], 6)

    # Negative control 3: False divisor cap T=2 on Q'={6} (tau(6)=4 > 2) MUST be rejected
    neg_bad_divisor_cap_rejected = not validate_divisor_bound([6], Fraction(2, 1))

    # Negative control 4: Delayed sieve trap: claiming x=2 (which satisfies 2==2 mod 4, but 2 < 4)
    # is sifted by {4: 2} MUST be rejected
    neg_delayed_cutoff_rejected = not check_delayed_sieve_bridge([4], {4: 2}, 2, True)

    pos_ok = pos_dyadic and pos_recomp and pos_dom and pos_thm4 and pos_bridge
    neg_ok = (
        neg_reversed_dom_rejected
        and neg_non_dyadic_rejected
        and neg_bad_divisor_cap_rejected
        and neg_delayed_cutoff_rejected
    )
    return (pos_ok and neg_ok), {
        "positive_controls": {
            "incoherent_dyadic_valid": pos_dyadic,
            "crt_matches_direct_exact": pos_recomp,
            "moment_domination_holds": pos_dom,
            "theorem4_harmonic_holds": pos_thm4,
            "delayed_sieve_bridge_exact": pos_bridge,
        },
        "negative_controls": {
            "reversed_moment_domination_rejected": neg_reversed_dom_rejected,
            "non_dyadic_modulus_rejected": neg_non_dyadic_rejected,
            "false_divisor_cap_rejected": neg_bad_divisor_cap_rejected,
            "delayed_cutoff_violation_rejected": neg_delayed_cutoff_rejected,
        },
        "positive_control_passed": pos_ok,
        "negative_controls_passed": neg_ok,
    }


def make_residue_assignments(Q: list[int]) -> list[tuple[str, dict[int, int]]]:
    """Deterministic coherent, genuinely incoherent (including negative residues),
    and greedy-min-footprint residue assignments."""
    Q_sorted = sorted(Q)
    cases: list[tuple[str, dict[int, int]]] = [
        ("coherent_zero", {q: 0 for q in Q_sorted}),
        ("coherent_shift_1", {q: 1 for q in Q_sorted}),
        ("incoherent_index", {q: i for i, q in enumerate(Q_sorted)}),
        ("incoherent_negative", {q: -(q // 2) - (i % 2) for i, q in enumerate(Q_sorted)}),
        ("incoherent_half", {q: (q // 2) for q in Q_sorted}),
        ("incoherent_parity_alt", {q: (i % 2) + 2 * (q // 3) for i, q in enumerate(Q_sorted)}),
    ]
    # Greedy residue assignment trying to maximize collisions on a small window
    # (attempts to minimize footprint mu(Q, a), stressing our lower bounds).
    W = min(lcm_list(Q_sorted), 2520)
    covered = [False] * W
    greedy: dict[int, int] = {}
    for q in Q_sorted:
        best_r = 0
        best_new = W + 1
        for r in range(q):
            new_hits = sum(1 for x in range(r, W, q) if not covered[x])
            if new_hits < best_new:
                best_new = new_hits
                best_r = r
        greedy[q] = best_r
        for x in range(best_r, W, q):
            covered[x] = True
    cases.append(("greedy_min_footprint", greedy))
    return cases


def verify_instance(Q0: int, label: str, Q: list[int]) -> dict:
    assert validate_dyadic(Q, Q0), f"Invalid dyadic set {label}"
    L = lcm_list(Q)
    H_Q0 = harmonic_exact(Q0)
    delta = Fraction(len(Q), Q0)
    zeros = {q: 0 for q in Q}

    # Exact zero-shift moments via BOTH direct enumeration and CRT
    mu_0, dir_m0 = direct_period_stats(Q, zeros, max_k=4)
    crt_m0 = crt_moments_exact(Q, zeros, max_k=3)
    assert dir_m0[:3] == crt_m0, f"CRT vs Direct mismatch on zero shift for {label}"

    # Verify sum 1/q == M_1(Q, 0) and sum 1/lcm(q,r) == M_2(Q, 0)
    s1_Q = sum((Fraction(1, q) for q in Q), Fraction(0, 1))
    s2_Q = sum((Fraction(1, math.lcm(q, r)) for q in Q for r in Q), Fraction(0, 1))
    assert dir_m0[0] == s1_Q and dir_m0[1] == s2_Q

    # Divisor truncation Q' = {q in Q : tau(q) <= T} with T = 2 * Q0 * H_Q0 / |Q|
    T = Fraction(2 * Q0, len(Q)) * H_Q0
    Qp = [q for q in Q if Fraction(num_divisors(q), 1) <= T]
    assert validate_divisor_bound(Qp, T)
    assert 2 * len(Qp) >= len(Q), f"Markov truncation failed for {label}"

    # Verify exact Euler totient gcd identity on Q':
    #   sum_{q,r in Q'} gcd(q,r) == sum_{d=1}^{Q0} phi(d) * c(d)^2
    gcd_direct = sum(math.gcd(q, r) for q in Qp for r in Qp)
    gcd_totient = sum(euler_phi(d) * (sum(1 for q in Qp if q % d == 0) ** 2) for d in range(1, Q0 + 1))
    assert gcd_direct == gcd_totient, f"Totient gcd identity failed for {label}"

    # Verify Theorem 3 exact second-moment bound on Q'
    s1_Qp = sum((Fraction(1, q) for q in Qp), Fraction(0, 1))
    s2_Qp = sum((Fraction(1, math.lcm(q, r)) for q in Qp for r in Qp), Fraction(0, 1))
    assert s2_Qp <= Fraction(4 * len(Qp), Q0) * T, f"Theorem 3 second-moment bound failed for {label}"
    thm2_bound_Q = (s1_Q * s1_Q) / s2_Q
    thm2_bound_Qp = (s1_Qp * s1_Qp) / s2_Qp
    thm3_bound = Fraction(len(Qp), 4 * Q0) / T
    thm4_harm_bound = (delta * delta) / (16 * H_Q0)

    # Verify H_{Q0} <= log(Q0) + 1
    assert float(H_Q0) <= math.log(Q0) + 1.0 + 1e-15

    # Verify all residue assignments
    min_mu = Fraction(2, 1)
    assignments = make_residue_assignments(Q)
    checked_assignments = 0
    genuinely_incoherent_count = 0
    for name, a in assignments:
        coherent = is_pairwise_coherent(Q, a)
        if not coherent:
            genuinely_incoherent_count += 1
        mu_a, dir_ma = direct_period_stats(Q, a, max_k=4)
        crt_ma = crt_moments_exact(Q, a, max_k=3)
        # Independent recomputation agreement (exact Fraction equality)
        assert dir_ma[:3] == crt_ma, f"CRT != Direct for {label}/{name}"
        # Theorem 1: exact moment 1 equality & all-order domination k=1..4
        assert dir_ma[0] == s1_Q, f"Moment 1 failed for {label}/{name}"
        for k_idx in range(4):
            assert dir_ma[k_idx] <= dir_m0[k_idx], f"Moment {k_idx+1} dom failed for {label}/{name}"
        # Theorem 2: Cauchy-Schwarz on Q and on Q'
        assert mu_a >= thm2_bound_Q, f"Theorem 2 (Q) failed for {label}/{name}"
        assert mu_a >= thm2_bound_Qp, f"Theorem 2 (Q') failed for {label}/{name}"
        # Theorem 3 & Theorem 4: exact rational lower bounds
        assert mu_a >= thm3_bound, f"Theorem 3 failed for {label}/{name}"
        assert mu_a >= thm4_harm_bound, f"Theorem 4 harmonic failed for {label}/{name}"
        # Theorem 5: delayed sieve agrees with periodic sieve for all x >= max(Q)
        M_max = max(Q)
        for x in range(M_max, M_max + min(L, 200)):
            per_hit = any((x - a[q]) % q == 0 for q in Q)
            del_hit = any((q <= x and (x - a[q]) % q == 0) for q in Q)
            assert per_hit == del_hit, f"Theorem 5 failed at x={x} for {label}/{name}"
        if mu_a < min_mu:
            min_mu = mu_a
        checked_assignments += 1

    if has_noncoprime_pair(Q):
        assert genuinely_incoherent_count >= 2, (
            f"Expected >=2 genuinely incoherent assignments for {label}, got {genuinely_incoherent_count}"
        )

    return {
        "label": label,
        "Q0": Q0,
        "card_Q": len(Q),
        "card_Qp": len(Qp),
        "lcm_Q": L,
        "assignments_checked": checked_assignments,
        "genuinely_incoherent_assignments": genuinely_incoherent_count,
        "min_mu_exact": str(min_mu),
        "mu_zero_exact": str(mu_0),
        "thm2_bound_Q": str(thm2_bound_Q),
        "thm3_bound": str(thm3_bound),
        "thm4_harmonic_bound": str(thm4_harm_bound),
    }


def exact_sum_inv_lcm_totient(Q0: int, Qp: list[int]) -> Fraction:
    """Exact Fraction computation of sum_{q,r in Qp} 1/lcm(q,r) via Euler totient identity:
    sum_{q,r in Qp} gcd(q,r)/(q*r) == sum_{d=1}^{Q0} phi(d) * (sum_{q in Qp, d|q} 1/q)^2."""
    total = Fraction(0, 1)
    for d in range(1, Q0 + 1):
        s_d = sum((Fraction(1, q) for q in Qp if q % d == 0), Fraction(0, 1))
        if s_d:
            total += Fraction(euler_phi(d), 1) * s_d * s_d
    return total


def independently_recompute_experiment_rows(exp_path: pathlib.Path) -> str:
    """Independently recompute Theorem 3 sums/bounds (all 4 large rows) and Theorem 4 bounds
    (all 6 exact rows) from experiments/results.json using exact Fraction arithmetic."""
    assert exp_path.exists(), f"Missing required benchmark file: {exp_path}"
    exp_data = json.loads(exp_path.read_text(encoding="utf-8"))
    exact_cases = exp_data.get("exact_cases", [])
    large_checks = exp_data.get("large_thm3_checks", [])
    assert isinstance(exact_cases, list) and len(exact_cases) > 0
    assert isinstance(large_checks, list) and len(large_checks) > 0

    # Independently recompute exact Theorem 4 bounds for every exact_case from (Q0, Q_size)
    for row in exact_cases:
        Q0 = int(row["Q0"])
        q_sz = int(row["Q_size"])
        delta = Fraction(q_sz, Q0)
        H_Q0 = harmonic_exact(Q0)
        thm4_h_exact = (delta * delta) / (16 * H_Q0)
        thm4_l_float = float(delta * delta) / (16.0 * (math.log(Q0) + 1.0))
        assert abs(row["thm4_harmonic_bound"] - float(thm4_h_exact)) < 1e-12
        assert abs(row["thm4_log_bound"] - thm4_l_float) < 1e-12
        assert float(thm4_h_exact) >= thm4_l_float - 1e-15

    # Independently recompute EVERY large_thm3_checks row from Q0 alone in 100% exact Fraction
    for row in large_checks:
        Q0 = int(row["Q0"])
        Q_full = [q for q in range(1, Q0 + 1) if Q0 <= 2 * q]
        H_Q0 = harmonic_exact(Q0)
        T = Fraction(2 * Q0, len(Q_full)) * H_Q0
        Qp = [q for q in Q_full if Fraction(num_divisors(q), 1) <= T]
        assert len(Q_full) == row["Q_size"] and len(Qp) == row["Qp_size"]
        s2_exact = exact_sum_inv_lcm_totient(Q0, Qp)
        ub_exact = Fraction(4 * len(Qp), Q0) * T
        # Exact rational Theorem 3 inequality with ZERO floating-point tolerance
        assert s2_exact <= ub_exact, f"Exact Fraction Theorem 3 bound failed for Q0={Q0}"
        # Cross-check against JSON float serialization
        assert abs(float(s2_exact) - row["exact_sum_inv_lcm"]) < 1e-12
        assert abs(float(ub_exact) - row["thm3_upper_bound"]) < 1e-12

    return f"exact_Fraction_recomputed_{len(large_checks)}_large_thm3_and_{len(exact_cases)}_exact_thm4_rows"


def run_verify() -> tuple[bool, dict]:
    test_families: list[tuple[int, str, list[int]]] = [
        (4, "Q0=4 full", [2, 3, 4]),
        (6, "Q0=6 full", [3, 4, 5, 6]),
        (8, "Q0=8 full", [4, 5, 6, 7, 8]),
        (8, "Q0=8 evens", [4, 6, 8]),
        (10, "Q0=10 full", [5, 6, 7, 8, 9, 10]),
        (10, "Q0=10 composites", [6, 8, 9, 10]),
        (12, "Q0=12 full", [6, 7, 8, 9, 10, 11, 12]),
        (12, "Q0=12 evens", [6, 8, 10, 12]),
        (12, "Q0=12 odds", [7, 9, 11]),
        (14, "Q0=14 composites", [8, 9, 10, 12, 14]),
        (16, "Q0=16 evens", [8, 10, 12, 14, 16]),
        (16, "Q0=16 smooth", [8, 9, 10, 12, 15, 16]),
        (18, "Q0=18 composites", [9, 10, 12, 14, 15, 16, 18]),
        (20, "Q0=20 evens", [10, 12, 14, 16, 18, 20]),
        (24, "Q0=24 smooth", [12, 15, 16, 18, 20, 24]),
    ]

    summaries = []
    total_assignments = 0
    total_genuinely_incoherent = 0
    for Q0, label, Q in test_families:
        info = verify_instance(Q0, label, Q)
        summaries.append(info)
        total_assignments += info["assignments_checked"]
        total_genuinely_incoherent += info["genuinely_incoherent_assignments"]

    exp_path = pathlib.Path(__file__).resolve().parent.parent / "experiments" / "results.json"
    exp_crosscheck = independently_recompute_experiment_rows(exp_path)

    return True, {
        "families_checked": len(summaries),
        "total_assignments_checked": total_assignments,
        "total_genuinely_incoherent_assignments": total_genuinely_incoherent,
        "negative_residues_tested": True,
        "arithmetic_mode": "exact_rational_Fraction",
        "independent_methods": ["direct_period_L_enumeration", "iterated_CRT_moment_sum", "euler_totient_gcd_identity"],
        "experiment_crosscheck": exp_crosscheck,
        "independent_recomputation": True,
        "samples": summaries[:6],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent from-scratch checker for Erdős #25")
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
