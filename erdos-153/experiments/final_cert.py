#!/usr/bin/env python3
"""
Final integer certificate generator for the uniform-M step-kernel bound (general W bands).

Pointwise gap inequality (Lean `pointwise_gap_quad`):  for all d >= 1,
    d^2 >= 2 H d - K + e_W(d),     e_W(d) = (W+1-d)(W+2-d) for d <= W, else 0,
which holds with K = 2 j H - j^2, j = round(H), iff H >= H_min(W) = W + 3/2  (all constraints
tight at H_min; K_min = (W+1)(W+2)).  Band structure (Lean `band_e4_lower_32`, generalised):
    sum_r e_W(d_r) >= (1/2) sum_ij B_ij n_i n_j - O(n) - (D/M) sum_l l k_l,
    B_ij = (W+1) * sum_{l=1}^W [|i-j| <= k_l - 1].

Certificate data written for Lean (all integers):
    H_num[p] = s * H_p        (s = scaling, 10 or 100)
    j_int[p] = round(H_p)
    W_int[i] = integer Schur weights
    shift    = 100 * sigma     M_100 i j = 10 * K_10 (p_idx i j) + shift - 100 * B_int i j
    R        = 800 sum H - 200 sum_l l k_l   (makes the kappa-coefficient vanish; with
               H_num = 10 H:  R = 80 * sum H_num - 200 * sum_l l k_l)
and the Schur rows  sum_j M_100 i j * W_int j <= R * W_int i are checked exactly.

Usage: python3 final_cert.py --M 256 --W 3 --out schur_cert_256.json [--s 10]
"""
import argparse
import json
import sys
import time
from fractions import Fraction

import numpy as np


def pidx(M):
    I = np.arange(M)
    return np.minimum(I[:, None] + I[None, :], 2 * M - 2 - I[:, None] - I[None, :])


def band_matrix(M, ks, W):
    D = np.abs(np.arange(M)[:, None] - np.arange(M)[None, :])
    return (W + 1) * sum((D <= k - 1).astype(float) for k in ks)


def envelope(H, W):
    return np.maximum(W + 1, np.floor(H + 0.5)).astype(int)


def pav_antitone(y):
    v = y[::-1].copy(); vals = []; wts = []
    for x in v:
        vals.append(x); wts.append(1.0)
        while len(vals) > 1 and vals[-2] > vals[-1]:
            w = wts[-2] + wts[-1]; m = (vals[-2] * wts[-2] + vals[-1] * wts[-1]) / w
            vals = vals[:-2] + [m]; wts = wts[:-2] + [w]
    return np.concatenate([np.full(int(w), val) for val, w in zip(vals, wts)])[::-1]


def ascent(M, ks, W, H0=None, iters=3000, step=0.08):
    P = pidx(M); B = band_matrix(M, ks, W); hmin = W + 1.5
    proj = lambda y: np.maximum(hmin, pav_antitone(y))
    H = hmin + 16.0 / np.sqrt(np.arange(M) + 1.0) if H0 is None else proj(H0.copy())
    sigma = 25.0
    best = (-np.inf, None, None, None)
    for _ in range(iters):
        J = envelope(H, W)
        G = (2.0 * J * H - J * J)[P] - B
        A = (8.0 * H.sum() - 2.0 * sum((l + 1) * k for l, k in enumerate(ks))) / M
        lam, vec = np.linalg.eigh(G + sigma)
        v = vec[:, -1]
        x = A - lam[-1] / M
        c = sigma + (x if x >= 0 else 2 * x)
        if c > best[0]:
            best = (c, H.copy(), J.copy(), sigma, v.copy())
        sums = np.bincount(P.ravel(), weights=np.outer(v, v).ravel(), minlength=M)
        mult = 1.0 if x >= 0 else 2.0
        gH = (8.0 - mult * 2.0 * J * sums) / M
        gs = 1.0 - mult * v.sum() ** 2 / M
        H = proj(H + step * gH)
        sigma = max(0.0, sigma + step * gs * 5.0)
    return best


def optimize(M, ks, W, iters=3000):
    c, H, J, sg, v = ascent(M, ks, W, iters=iters, step=0.08 * M / 32)
    c, H, J, sg, v = ascent(M, ks, W, H0=H, iters=iters, step=0.03 * M / 32)
    return c, H, J, sg, v


def integer_certificate(M, ks, W, H, sigma, v, s):
    """Round H to the grid 1/s, build integer tables, exact Schur check, exact constant."""
    Hn = [int(round(x * s)) for x in H]                 # H_num, scaled by s
    J = [max(W + 1, (h * 2 + s) // (2 * s)) for h in Hn]  # round(H) with H = h/s
    K10 = [2 * J[p] * Hn[p] - s * J[p] * J[p] for p in range(M)]   # s*K_p
    P = pidx(M)
    Bint = band_matrix(M, ks, W).astype(int)
    sumH = sum(Hn)
    sumlk = sum((l + 1) * k for l, k in enumerate(ks))
    # R = 800 sum H - 200 sum l k_l  with sum H = sumH/s
    assert (800 * sumH) % s == 0 and (200 * sumlk) % 1 == 0
    R = 800 * sumH // s - 200 * sumlk
    # M_100[i,j] = 100*(K_p - B_ij) + shift, with 100*K_p = 10*K10
    kfac = 100 // s          # 100 * K_p = kfac * K10[p]
    # weights from the Perron vector of G + sigma J (integer, scale alpha)
    best = None
    for alpha in (200, 500, 1000, 2000, 5000):
        Wi = [max(1, int(round(alpha * x))) for x in (v / v.min())]
        sumW = sum(Wi)
        # Schur: sum_j (100 G_ij + shift) W_j <= R W_i  <=>  shift <= (R W_i - 100 (G W)_i) / sumW
        numer = min(R * Wi[i] - sum((kfac * K10[P[i, j]] - 100 * int(Bint[i, j])) * Wi[j] for j in range(M))
                    for i in range(M))
        shift_i = numer // sumW
        if best is None or shift_i > best[0]:
            best = (shift_i, Wi, numer, sumW)
    shift, Wi, numer, sumW = best
    assert shift >= 0
    # exact re-check with Fractions of the row inequalities for the integer tables
    # exact integer Schur rows: sum_j (kfac*K10[p_idx i j] + shift - 100*B_ij) * W_j <= R * W_i
    rows = []
    for i in range(M):
        lhs = sum((kfac * K10[P[i, j]] + shift - 100 * int(Bint[i, j])) * Wi[j] for j in range(M))
        rhs = R * Wi[i]
        assert lhs <= rhs, (i, lhs, rhs)
        rows.append(rhs - lhs)
    # exact constant: Q (n+1)/n >= shift/100  (kappa-coefficient vanishes exactly)
    kappa_coeff = Fraction(8 * sumH, s) - 2 * sumlk - Fraction(R, 100)
    assert kappa_coeff == 0, kappa_coeff
    cert = dict(M=M, W=W, k=[int(k) for k in ks], s=s, H_num=Hn, j_int=J, K_s=K10, W_int=Wi,
                shift=int(shift), R=int(R), C=shift / 100.0, min_slack=int(min(rows)),
                sumW=sumW)
    return cert


def lean_tables(cert):
    M = cert["M"]

    def nested(name, arr):
        def rec(lo, hi, depth):
            pad = "  " * depth
            if hi - lo == 1:
                return f"{pad}{arr[lo]}"
            mid = (lo + hi) // 2
            return f"{pad}if i < {mid} then\n" + rec(lo, mid, depth + 1) + f"\n{pad}else\n" + rec(mid, hi, depth + 1)
        return f"def {name} (p : Fin {M}) : ℕ :=\n  let i := p.1\n" + rec(0, M, 1) + "\n"
    return (nested("H_num", cert["H_num"]) + "\n" + nested("j_int", cert["j_int"]) + "\n"
            + nested("W_int", cert["W_int"]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=256)
    ap.add_argument("--W", type=int, default=3)
    ap.add_argument("--ks", nargs="+", type=int, default=None)
    ap.add_argument("--s", type=int, default=10)
    ap.add_argument("--iters", type=int, default=3000)
    ap.add_argument("--out", default=None)
    ap.add_argument("--lean", default=None, help="write nested-if Lean tables here")
    args = ap.parse_args()
    M, W = args.M, args.W
    ks = args.ks or [max(1, int(round(M * f))) for f in ([0.84, 0.44, 0.16][:W] if W == 3 else
                                                          [1 - (l + 1) / (W + 1) for l in range(W)])]
    if W == 2:
        ks = args.ks or [int(0.9 * M), int(0.3 * M)]
    if W == 1:
        ks = args.ks or [int(0.6 * M)]
    t0 = time.time()
    c, H, J, sg, v = optimize(M, ks, W, iters=args.iters)
    cert = integer_certificate(M, ks, W, H, sg, v, args.s)
    print(f"M={M} W={W} ks={ks} continuous C={c:.5f}  integer certificate C={cert['C']:.2f} "
          f"shift={cert['shift']} R={cert['R']} min_slack={cert['min_slack']} H[0]={H[0]:.2f} "
          f"J[0]={J[0]} [{time.time() - t0:.0f}s]")
    if args.out:
        json.dump(cert, open(args.out, "w"), indent=1)
    if args.lean:
        open(args.lean, "w").write(lean_tables(cert))


if __name__ == "__main__":
    main()
