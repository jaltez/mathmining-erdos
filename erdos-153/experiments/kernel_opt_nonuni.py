#!/usr/bin/env python3
"""
Non-uniform (endpoint-refined) grid variant of kernel_opt.py.

Grid: cut points 0 = c_0 < c_1 < ... < c_M = 1 (fractions of D), symmetric (c_{M-1-i} = 1 - c_i).
Bin i = [c_i, c_{i+1}), width δ_i.  H_p antitone step heights, K_p = 2 j_p H_p - j_p^2.

Step A (exact):      sum_r 2 H(m_r) d_r  >=  4 D * sum_p H_p δ_p.
K-coupling:          for a ∈ bin i, b ∈ bin j, a+b ∈ D*[c_i+c_j, c_{i+1}+c_{j+1}), so with
                     fold(x) = min(x, 2-x),  K(fold((a+b)/D)) <= K̃_ij := K(bin(fold_min_ij)),
                     fold_min_ij = min(fold(c_i+c_j), fold(c_{i+1}+c_{j+1}))   (fold concave).
Bands:               B_ij = (W+1) * sum_l [ c_{max(i,j)+1} - c_{min(i,j)} <= ρ_l ],  cost 2 κ sum_l l ρ_l.
Schur (weighted):    sum_ij G_ij c_i c_j <= Λ' * sum_i c_i^2 / δ_i,   Λ' = λ_max(Ω^{-1/2} G Ω^{-1/2}),
                     with sum_i (D/δ_i) c_i^2 <= κ (the per-bin Cauchy-Schwarz L² bound).
Shifted test:        G + σ J,   C = σ + (A - Λ'_σ)  [κ=1]  or σ + 2(A - Λ'_σ)  [κ=2],  A = 4 Σ H_p δ_p - 2 Σ l ρ_l.

This reduces exactly to the uniform-grid computation when all δ_i = 1/M.
"""
import json
import sys
import time

import numpy as np


def uniform_grid(M):
    return np.linspace(0, 1, M + 1)


def refined_grid(M, K):
    """Uniform M bins, with the first and last bin each split geometrically K times."""
    left = [0.0]
    d = 1.0 / M
    for k in range(K):
        left.append(d / 2 ** (K - k))
    left = sorted(set(round(x, 15) for x in left))
    mid = [i / M for i in range(2, M)]
    cuts = sorted(set(left + [1 - x for x in left] + mid))
    return np.array(cuts)


def envelope(H):
    return np.maximum(4, np.floor(H + 0.5)).astype(int)


def fold(x):
    return np.minimum(x, 2.0 - x)


class Grid:
    def __init__(self, cuts, W=3):
        self.c = np.asarray(cuts, float)
        self.M = len(cuts) - 1
        self.delta = np.diff(self.c)
        self.omega = 1.0 / self.delta          # D/δ_i with D = 1
        self.W = W
        I = np.arange(self.M)
        lo = self.c[I][:, None] + self.c[I][None, :]
        hi = self.c[I + 1][:, None] + self.c[I + 1][None, :]
        fmin = np.minimum(fold(lo), fold(hi))
        # bin index of fmin: p = #{cuts <= fmin} - 1, clipped
        self.pidx = np.clip(np.searchsorted(self.c, fmin, side="right") - 1, 0, self.M - 1)
        # band table for a given radius ρ: pairs whose whole bin-gap has length <= ρ
        self.gap = self.c[I + 1][:, None] - self.c[I][None, :]   # gap between bins i (lo) and j (hi), symmetric
        self.gap = np.maximum(self.gap, self.gap.T)

    def bands(self, rhos):
        return (self.W + 1) * sum((self.gap <= r + 1e-12).astype(float) for r in rhos)

    def G(self, H, J, rhos):
        K = 2.0 * J * H - J * J
        return K[self.pidx] - self.bands(rhos)


def lam_shift(G, sigma, omega):
    X = G + sigma
    s = np.sqrt(omega)
    Xs = X / np.outer(s, s)
    lam, vec = np.linalg.eigh(Xs)
    return lam[-1], vec[:, -1], Xs


def C_value(g, H, J, rhos, sigma):
    G = g.G(H, J, rhos)
    assert G.min() > -1e-9, f"G must be nonneg entrywise, min={G.min():.3f}"
    A = 8.0 * (H * g.delta).sum() - 2.0 * sum((l + 1) * r for l, r in enumerate(rhos))
    lam, w, _ = lam_shift(G, sigma, g.omega)
    x = A - lam
    return sigma + (x if x >= 0 else 2 * x), A, lam


def pav_antitone(y):
    v = y[::-1].copy(); vals = []; wts = []
    for x in v:
        vals.append(x); wts.append(1.0)
        while len(vals) > 1 and vals[-2] > vals[-1]:
            w = wts[-2] + wts[-1]; m = (vals[-2] * wts[-2] + vals[-1] * wts[-1]) / w
            vals = vals[:-2] + [m]; wts = wts[:-2] + [w]
    return np.concatenate([np.full(int(w), val) for val, w in zip(vals, wts)])[::-1]


def project(H):
    return np.maximum(4.5, pav_antitone(H))


def ascent(g, rhos, H0=None, iters=3000, step=0.08, verbose=False):
    M = g.M
    H = 4.5 + 16.0 / np.sqrt(np.arange(M) + 1.0) if H0 is None else H0.copy()
    H = project(H)
    sigma = 25.0
    best = (-np.inf, None, None, None)
    for it in range(iters):
        J = envelope(H)
        G = g.G(H, J, rhos)
        A = 8.0 * (H * g.delta).sum() - 2.0 * sum((l + 1) * r for l, r in enumerate(rhos))
        lam, w, _ = lam_shift(G, sigma, g.omega)
        x = A - lam
        c = sigma + (x if x >= 0 else 2 * x)
        if c > best[0]:
            best = (c, H.copy(), J.copy(), sigma)
        v = w / np.sqrt(g.omega)            # v_i = w_i / sqrt(ω_i)
        vv = np.outer(v, v)
        sums = np.bincount(g.pidx.ravel(), weights=vv.ravel(), minlength=M)
        mult = 1.0 if x >= 0 else 2.0
        gH = 8.0 * g.delta - mult * 2.0 * J * sums
        gs = 1.0 - mult * (w / np.sqrt(g.omega)).sum() ** 2
        pre = np.sqrt(g.delta.max() / g.delta)  # precondition: fine bins get larger steps
        H = project(H + step * pre * gH)
        sigma = max(0.0, sigma + step * gs * 5.0)
        if verbose and it % 500 == 0:
            print(f"      it {it}: C={c:.5f}", file=sys.stderr)
    return best


def coordinate_bands(g, rhos0=None, iters=3000, verbose=False):
    W = g.W
    if rhos0 is None:
        rhos0 = [0.84, 0.44, 0.16][:W]  # from the uniform-grid optimum
    rhos = list(rhos0)
    c, H, J, sg = ascent(g, rhos, iters=iters, verbose=verbose)
    improved = True
    while improved:
        improved = False
        for l in range(W):
            for dr in (+0.01, -0.01, +0.02, -0.02, +0.04, -0.04, +0.08, -0.08):
                rn = list(rhos); rn[l] = round(rn[l] + dr, 6)
                if rn[l] <= 0.005 or rn[l] > 1.0:
                    continue
                lo = rn[l + 1] + 0.005 if l + 1 < W else 0.005
                hi = rn[l - 1] - 0.005 if l > 0 else 1.0
                if rn[l] < lo or rn[l] > hi:
                    continue
                res = ascent(g, rn, H0=H, iters=iters)
                if res[0] > c + 1e-6:
                    c, H, J, sg = res; rhos = rn; improved = True
                    if verbose:
                        print(f"  rhos -> {[round(r, 3) for r in rhos]}  C={c:.5f}", file=sys.stderr)
                    break
    c, H, J, sg = ascent(g, rhos, H0=H, iters=6000, step=0.03)
    return c, H, J, rhos, sg


def main():
    out = {}
    configs = []
    for arg in sys.argv[1:]:
        if arg.startswith("u"):
            configs.append(("uniform", int(arg[1:])))
        elif arg.startswith("r"):
            M, K = arg[1:].split("x")
            configs.append((f"refined M={M} K={K}", refined_grid(int(M), int(K))))
    for name, val in configs:
        cuts = uniform_grid(val) if name == "uniform" else val
        g = Grid(cuts, W=3)
        t0 = time.time()
        c, H, J, rhos, sg = coordinate_bands(g, iters=1500)
        dt = time.time() - t0
        print(f"{name:22s} bins={g.M:4d}  rhos={[round(r, 3) for r in rhos]}  sigma={sg:.3f}  "
              f"C={c:.5f}  floor2dp={np.floor(c * 100) / 100:.2f}  H[0]={H[0]:.1f} H[-1/2]={H[g.M // 2]:.3f}  [{dt:.0f}s]")
        out[name] = dict(M=g.M, C=float(c), rhos=[float(r) for r in rhos], H=H.tolist(), cuts=g.c.tolist())
    json.dump(out, open("kernel_opt_nonuni.json", "w"), indent=1)


if __name__ == "__main__":
    main()
