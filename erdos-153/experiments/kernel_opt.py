#!/usr/bin/env python3
"""
Gate-2 numerics for the general-M step-kernel bound on Erdos #153 (Prieto's method,
discretised exactly as in lean/Erdos153.lean Sections 3-5).

Setup (M bins per half).  Antitone step heights H_p >= 4.5 (p = 0..M-1, folded index
p = min(i+j, 2M-2-i-j)), envelope j_p = max(4, round(H_p)), K_p = 2 j_p H_p - j_p^2,
W nested bands (k_l, l = 1..W) with B_ij = (W+1) * sum_l [|i-j| <= k_l - 1],
G_H[i,j] = K_{p(i,j)} - B_ij  (entrywise >= 0),   A := (8 sum_p H_p - 2 sum_l l k_l) / M.

The Lean proof chain gives, for every Sidon set with kappa = D/n^2 in [1,2):

    Q (n+1)/n  >=  kappa * A - sum_ij G_ij c_i c_j - o(1),   sum c = 1,  sum c^2 <= kappa / M.

The AM-GM Schur test in `schur_amgm_32` is run on the SHIFTED matrix G + sigma*J
(J = all ones; sigma = 25.04 in the published file):   c^T (G + sigma J) c <= Lambda sum c^2,
hence  sum G c c <= Lambda kappa / M - sigma  and

    Q (n+1)/n  >=  kappa (A - Lambda/M) + sigma - o(1)
              >=  sigma + (A - Lambda/M) if A >= Lambda/M,  else sigma + 2 (A - Lambda/M)
              =:  C(H, k, sigma).

Because sum c = 1 is known, the shifted test is strictly tighter than the plain Schur test
on G (which only gives Lambda = lambda_max(G)); with W = Perron vector of G + sigma J the
test is tight for max{c^T G c : c >= 0, sum c = 1, ||c||^2 <= kappa/M}.

C is jointly concave in (H, sigma): K_p(H_p) = H_p^2 - (H_p - round H_p)^2 is convex in H_p,
so G(H) is convex entrywise, lambda_max(G(H) + sigma J) is jointly convex, and A is linear.
We therefore maximise C by projected subgradient ascent with exact eigendecompositions
(no SDP solver), then coordinate-ascend on the integer bands.

Usage:
  python3 kernel_opt.py --validate                 # reproduce the published M=32 certificate
  python3 kernel_opt.py --Ms 32 64 128 256 --W 3   # optimised constant per M
"""
import argparse
import json
import sys
import time

import numpy as np


def pidx(M):
    I = np.arange(M)
    return np.minimum(I[:, None] + I[None, :], 2 * M - 2 - I[:, None] - I[None, :])


def band_matrix(M, ks, W):
    D = np.abs(np.arange(M)[:, None] - np.arange(M)[None, :])
    return (W + 1) * sum((D <= k - 1).astype(float) for k in ks)


def envelope(H):
    return np.maximum(4, np.floor(H + 0.5)).astype(int)


def K_of(H, J):
    return 2.0 * J * H - J * J


def build_G(M, H, J, ks, W, P=None):
    P = pidx(M) if P is None else P
    return K_of(H, J)[P] - band_matrix(M, ks, W)


def A_of(M, H, ks):
    return (8.0 * H.sum() - 2.0 * sum((l + 1) * k for l, k in enumerate(ks))) / M


def C_value(M, H, J, ks, W, sigma, P=None):
    G = build_G(M, H, J, ks, W, P)
    assert G.min() > -1e-9, f"G must be entrywise nonnegative, min={G.min():.3f}"
    A = A_of(M, H, ks)
    Lam = float(np.linalg.eigvalsh(G + sigma)[-1])
    x = A - Lam / M
    return sigma + (x if x >= 0 else 2.0 * x), A, Lam


def pav_antitone(y):
    """Projection onto the antitone cone (pool adjacent violators)."""
    # antitone projection of y == isotone projection of reversed y, reversed back
    v = y[::-1].copy()
    n = len(v)
    vals = []
    wts = []
    for i in range(n):
        vals.append(v[i]); wts.append(1.0)
        while len(vals) > 1 and vals[-2] > vals[-1]:
            w = wts[-2] + wts[-1]
            m = (vals[-2] * wts[-2] + vals[-1] * wts[-1]) / w
            vals = vals[:-2] + [m]; wts = wts[:-2] + [w]
    out = np.concatenate([np.full(int(w), val) for val, w in zip(vals, wts)])
    return out[::-1]


def project(H):
    return np.maximum(4.5, pav_antitone(H))


def ascent(M, ks, W, H0=None, iters=3000, step=0.08, P=None, verbose=False):
    """Projected subgradient ascent on C(H, sigma); H antitone >= 4.5, sigma >= 0."""
    P = pidx(M) if P is None else P
    B = band_matrix(M, ks, W)
    H = 4.5 + 16.0 / np.sqrt(np.arange(M) + 1.0) if H0 is None else H0.copy()
    H = project(H)
    sigma = 25.0
    best = (-np.inf, None, None, None)
    for it in range(iters):
        J = envelope(H)
        G = K_of(H, J)[P] - B
        lam, vec = np.linalg.eigh(G + sigma)
        v = vec[:, -1]
        A = A_of(M, H, ks)
        x = A - lam[-1] / M
        c = sigma + (x if x >= 0 else 2.0 * x)
        if c > best[0]:
            best = (c, H.copy(), J.copy(), sigma)
        # subgradients
        vx2 = v * v
        # d lam / d H_p = v^T (dG/dH_p) v = 2 J_p * sum_{(i,j): p(i,j)=p} v_i v_j
        sums = np.bincount(P.ravel(), weights=np.outer(v, v).ravel(), minlength=M)
        dlam_dH = 2.0 * J * sums
        mult = 1.0 if x >= 0 else 2.0
        gH = 8.0 / M - mult * dlam_dH / M
        gs = 1.0 - mult * (v.sum() ** 2) / M
        H = project(H + step * gH)
        sigma = max(0.0, sigma + step * gs * 5.0)
        if verbose and it % 500 == 0:
            print(f"      it {it}: C={c:.5f} sigma={sigma:.2f}", file=sys.stderr)
    return best


def coordinate_bands(M, W, ks0=None, verbose=False, iters=3000):
    if ks0 is None:
        ks0 = [max(1, int(round(M * (1.0 - 0.42 * l)))) for l in range(W)]
    ks = list(ks0)
    c, H, J, sg = ascent(M, ks, W, iters=iters, verbose=verbose)
    improved = True
    while improved:
        improved = False
        for l in range(W):
            for dk in (+1, -1, +2, -2, +4, -4, +8, -8):
                kn = list(ks); kn[l] += dk
                lo = kn[l + 1] + 1 if l + 1 < W else 1
                hi = kn[l - 1] - 1 if l > 0 else M
                if kn[l] < lo or kn[l] > hi:
                    continue
                res = ascent(M, kn, W, H0=H, iters=iters)
                if res[0] > c + 1e-6:
                    c, H, J, sg = res; ks = kn; improved = True
                    if verbose:
                        print(f"  bands -> {ks}  C={c:.5f}", file=sys.stderr)
                    break
    # final polish with more iterations and smaller step
    c, H, J, sg = ascent(M, ks, W, H0=H, iters=6000, step=0.03)
    return c, H, J, ks, sg


def direct_min(M, H, J, ks, W, iters=6000):
    """Independent check: min_{c>=0, sum c=1} M*A||c||^2 - c^T G c by projected gradient."""
    G = build_G(M, H, J, ks, W)
    A = A_of(M, H, ks)
    c = np.full(M, 1.0 / M)
    step = 0.5 / (M * A + np.abs(G).sum(1).max())
    best = np.inf
    for _ in range(iters):
        c = c - step * (2 * M * A * c - 2 * G @ c)
        c = np.maximum(c, 0); c /= c.sum()
        best = min(best, M * A * (c @ c) - c @ G @ c)
    return best


def validate_published():
    cert = json.load(open("schur_cert_32.json"))
    H = np.array(cert["H_num"], float) / 10.0
    J = np.array(cert["j_int"], int)
    ks = cert["k"]; M = 32
    G = build_G(M, H, J, ks, 3)
    print(f"[validate] lambda_max(100G + 2504J)/100 = {np.linalg.eigvalsh(100 * G + 2504)[ -1] / 100:.3f}"
          f"  (Lean certifies R/100 = 1462)")
    c, A, Lam = C_value(M, H, J, ks, 3, 25.04)
    print(f"[validate] published (H,k,sigma=25.04): A={A:.4f} Lambda={Lam:.2f} MA={M * A:.2f} -> C={c:.5f}")
    dm = direct_min(M, H, J, ks, 3)
    print(f"[validate] direct min over the simplex: {dm:.5f}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Ms", nargs="+", type=int, default=[32, 64, 128, 256])
    ap.add_argument("--W", type=int, default=3)
    ap.add_argument("--out", default=None)
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--iters", type=int, default=3000)
    args = ap.parse_args()
    if args.validate:
        validate_published(); return
    results, Hs, Js = {}, {}, {}
    for M in args.Ms:
        t0 = time.time()
        c, H, J, ks, sg = coordinate_bands(M, args.W, verbose=True, iters=args.iters)
        dm = direct_min(M, H, J, ks, args.W)
        dt = time.time() - t0
        print(f"M={M:4d} W={args.W} bands={ks} sigma={sg:.3f} C={c:.5f} (direct {dm:.5f})  "
              f"floor2dp={np.floor(c * 100) / 100:.2f}  H[0]={H[0]:.2f} H[1]={H[1]:.2f} H[-1]={H[-1]:.3f}  [{dt:.0f}s]")
        results[M] = dict(C=float(c), C_direct=float(dm), bands=[int(k) for k in ks], sigma=float(sg), seconds=dt)
        Hs[M] = H.tolist(); Js[M] = J.tolist()
    if args.out:
        json.dump(dict(results=results, H=Hs, J=Js, W=args.W), open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
