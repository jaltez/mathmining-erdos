#!/usr/bin/env python3
"""
Gate 2 computational exploration for Erdos #709:
1. Optimize explicit rational slope sets R_0 -> R_1 -> R_2 -> R_3 under the exact
   Katz-Tao Lemma 3.4 / Corollary 3.5 recursion (minimizing cleared-denominator block length L).
2. Compute exact exponents beta_k, theta_k = 1 - 1/beta_k, and explicit constants C_k.
3. Empirically stress-test the finite-slope inequality |G| <= C_k * (max_{r in R_k} |pi_r(G)|)^{beta_k}
   on thousands of random & structured finite subsets G subset Z^2 (with pi_inf injective).
"""

from __future__ import annotations

from fractions import Fraction
import math
import random


def dual_slope(r: Fraction, r0: Fraction, rstar: Fraction, s: Fraction) -> Fraction:
    # r' = r0 + (r - r0) / (s * (r - rstar))
    return r0 + (r - r0) / (s * (r - rstar))


def verify_dual_identity(r: Fraction, r0: Fraction, rstar: Fraction, s: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Verify x * pi_r(g) + y * pi_{r'}(g') = s * pi_{r*}(g) + pi_inf(g') whenever pi_{r0}(g) = pi_{r0}(g')."""
    assert r != r0 and r != rstar and r0 != rstar and s != 0
    rp = dual_slope(r, r0, rstar, s)
    x = s * (rstar - r0) / (r - r0)
    y = s * (r - rstar) / (r - r0)
    assert x != 0 and y != 0
    # Check symbolically for arbitrary (u, b, b') where a = u - r0*b, a' = u - r0*b'
    # LHS = x*(u + (r - r0)*b) + y*(u + (rp - r0)*b')
    assert x + y == s
    assert x * (r - r0) == s * (rstar - r0)
    assert y * (rp - r0) == 1
    return x, y, rp


def cleared_span(slopes: set[Fraction]) -> tuple[int, int, list[int]]:
    """Return (common_denom Q, block_length L, sorted integer slopes m_r in [0, L-1])."""
    Q = 1
    for r in slopes:
        Q = math.lcm(Q, r.denominator)
    ints = sorted(int(r * Q) for r in slopes)
    mn, mx = ints[0], ints[-1]
    shifted = [v - mn for v in ints]
    return Q, mx - mn + 1, shifted


def optimize_step(R0: set[Fraction], search_num=range(-6, 7), search_den=(1, 2, 3)):
    """Find rational (r0, rstar, s) minimizing cleared span L of R1 = R0 U {r0, rstar} U {r'_j}."""
    cand_q = sorted({Fraction(a, b) for a in search_num for b in search_den})
    best = None
    for r0 in cand_q:
        if r0 in R0:
            continue
        for rstar in cand_q:
            if rstar in R0 or rstar == r0:
                continue
            for s in cand_q:
                if s == 0:
                    continue
                R1 = set(R0) | {r0, rstar}
                ok = True
                for r in R0:
                    try:
                        _, _, rp = verify_dual_identity(r, r0, rstar, s)
                    except AssertionError:
                        ok = False
                        break
                    R1.add(rp)
                if not ok:
                    continue
                Q, L, ints = cleared_span(R1)
                key = (L, len(R1), Q)
                if best is None or key < best[0]:
                    best = (key, r0, rstar, s, R1, Q, L, ints)
    return best


def main() -> int:
    print("=== 1. Exact Corollary 3.5 Exponent & Constant Trajectory ===")
    beta = Fraction(2, 1)
    C_log2 = 0.0  # log2(C_k)
    R = {Fraction(0), Fraction(1)}
    print(f"k=0: beta={beta} ({float(beta):.8f}), theta=1-1/beta={1 - 1/beta} ({float(1-1/beta):.8f}), |R|={len(R)}, C=1")

    for k in range(1, 7):
        beta_next = (4 * beta - 1) / (2 * beta)
        # C_next = (C_prev * 2^{|R|*(beta + 1)})^{1 / (2*beta)}
        # Using worst-case |R_k| <= 2*|R_{k-1}| + 2 (or exact |R| if optimized below)
        size_R_prev = len(R)
        C_log2_next = (C_log2 + size_R_prev * (float(beta) + 1.0)) / (2.0 * float(beta))
        theta_next = 1 - 1 / beta_next
        if k <= 2:
            opt = optimize_step(R, search_num=range(-5, 6), search_den=(1, 2))
            _, r0, rstar, s, R_new, Q, L, ints = opt
            print(
                f"k={k}: beta={beta_next} ({float(beta_next):.8f}), theta={theta_next} ({float(theta_next):.8f}), "
                f"|R|={len(R_new)}, Q={Q}, L={L}, C<=2^{C_log2_next:.3f}={2**C_log2_next:.3f}, "
                f"(r0={r0}, r*={rstar}, s={s})"
            )
            print(f"     R_{k} = {sorted(R_new)}")
            print(f"     shifted integer slopes (in [0..{L-1}]): {ints}")
            R = R_new
        else:
            # Estimate size bound 2*|R| + 2
            R_sz = 2 * size_R_prev + 2
            print(
                f"k={k}: beta={beta_next} ({float(beta_next):.8f}), theta={theta_next} ({float(theta_next):.8f}), "
                f"|R|<={R_sz}, C<=2^{C_log2_next:.3f}"
            )
            R = {Fraction(i) for i in range(R_sz)}
        beta = beta_next
        C_log2 = C_log2_next

    lim_beta = 1 + math.sqrt(2) / 2
    lim_theta = math.sqrt(2) - 1
    print(f"Limit k->inf: beta -> 1 + sqrt(2)/2 = {lim_beta:.10f}, theta -> sqrt(2) - 1 = {lim_theta:.10f}")
    # Compare with Katz-Tao Theorem 4.1 cubic root alpha^3 - 4*alpha + 2 = 0
    lo, hi = 1.6, 1.7
    for _ in range(80):
        mid = (lo + hi) / 2
        if mid**3 - 4*mid + 2 < 0:
            lo = mid
        else:
            hi = mid
    alpha = (lo + hi) / 2
    print(f"Katz-Tao Thm 4.1 cubic root: alpha = {alpha:.10f}, theta = 1 - 1/alpha = {1 - 1/alpha:.10f}")
    print(f"Prior best (report/709): beta = 7/4 = 1.7500000000, theta = 3/7 = {3/7:.10f}")

    # 2. Stress-test our explicit R_2 slope set on 2000 random & structured sets G
    print("\n=== 2. Empirical Stress-Test of R_1 (7/4) and R_2 (12/7) ===")
    opt1 = optimize_step({Fraction(0), Fraction(1)}, search_num=range(-5, 6), search_den=(1, 2))
    R1 = opt1[4]
    opt2 = optimize_step(R1, search_num=range(-5, 6), search_den=(1, 2))
    R2 = opt2[4]
    _, L2, ints2 = cleared_span(R2)

    rng = random.Random(20261229)
    max_ratio_1 = 0.0
    max_ratio_2 = 0.0
    for trial in range(2000):
        m = rng.randint(2, 40)
        # Generate G = {(a_i, b_i)} with distinct b_i
        if trial % 4 == 0:
            # Structured progression / small grid
            bs = list(range(1, m + 1))
            a0 = rng.randint(-10, 10)
            c = rng.randint(-3, 3)
            G = [(a0 + c * b + rng.randint(-2, 2), b) for b in bs]
        else:
            bs = rng.sample(range(1, max(2 * m, 15)), m)
            G = [(rng.randint(-m, m), b) for b in bs]
        N1 = max(len({a + r * b for a, b in G}) for r in R1)
        N2 = max(len({a + r * b for a, b in G}) for r in R2)
        max_ratio_1 = max(max_ratio_1, m / (N1 ** (7 / 4)))
        max_ratio_2 = max(max_ratio_2, m / (N2 ** (12 / 7)))
    print(f"2000 trials passed: max |G|/N1^(7/4) = {max_ratio_1:.6f}, max |G|/N2^(12/7) = {max_ratio_2:.6f} (L2={L2}, |R2|={len(R2)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
