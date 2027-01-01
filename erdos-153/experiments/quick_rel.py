"""Relative-width endpoint grids + Adam ascent for the non-uniform step-kernel bound."""
import sys
import time

import numpy as np

sys.path.insert(0, ".")
import kernel_opt_nonuni as kn  # noqa: E402


def rel_grid(M, eps, K):
    """Uniform M bins in the middle; at each end K geometric levels of relative width eps,
    so the finest bin has width (1/M)(1+eps)^-K."""
    d = 1.0 / M
    left = [d * (1 + eps) ** (k - K) for k in range(K + 1)]      # ends at d
    left = [0.0] + left
    mid = [i * d for i in range(2, M)]                         # 2d .. (M-1)d
    cuts = sorted(set(round(x, 15) for x in left + [1 - x for x in left] + mid))
    return np.array(cuts)


def ascent_adam(g, rhos, H0=None, iters=4000, lr=0.05, verbose=False):
    M = g.M
    H = 4.5 + 16.0 / np.sqrt(np.arange(M) + 1.0) if H0 is None else kn.project(H0.copy())
    sigma = 25.0
    mH = np.zeros(M); vH = np.zeros(M); ms = 0.0; vs = 0.0
    b1, b2, eps_a = 0.9, 0.999, 1e-12
    best = (-np.inf, None, None, None)
    for it in range(1, iters + 1):
        J = kn.envelope(H)
        G = g.G(H, J, rhos)
        A = 8.0 * (H * g.delta).sum() - 2.0 * sum((l + 1) * r for l, r in enumerate(rhos))
        lam, w, _ = kn.lam_shift(G, sigma, g.omega)
        x = A - lam
        c = sigma + (x if x >= 0 else 2 * x)
        if c > best[0]:
            best = (c, H.copy(), J.copy(), sigma)
        v = w / np.sqrt(g.omega)
        sums = np.bincount(g.pidx.ravel(), weights=np.outer(v, v).ravel(), minlength=M)
        mult = 1.0 if x >= 0 else 2.0
        gH = 8.0 * g.delta - mult * 2.0 * J * sums
        gs = 1.0 - mult * (w / np.sqrt(g.omega)).sum() ** 2
        mH = b1 * mH + (1 - b1) * gH; vH = b2 * vH + (1 - b2) * gH * gH
        ms = b1 * ms + (1 - b1) * gs; vs = b2 * vs + (1 - b2) * gs * gs
        mHh = mH / (1 - b1 ** it); vHh = vH / (1 - b2 ** it)
        msh = ms / (1 - b1 ** it); vsh = vs / (1 - b2 ** it)
        H = kn.project(H + lr * mHh / (np.sqrt(vHh) + eps_a))
        sigma = max(0.0, sigma + lr * 5.0 * msh / (np.sqrt(vsh) + eps_a))
        if verbose and it % 1000 == 0:
            print(f"      it {it}: C={c:.5f}", file=sys.stderr)
    return best


def evaluate(name, cuts, rhos):
    g = kn.Grid(cuts, W=3)
    t0 = time.time()
    c, H, J, sg = ascent_adam(g, rhos, iters=4000, lr=0.05)
    c2, H, J, sg = ascent_adam(g, rhos, H0=H, iters=4000, lr=0.01)
    print(f"{name:18s} bins={g.M:3d} C={c2:.5f} sigma={sg:.2f} H[0]={H[0]:.1f} H[1]={H[1]:.1f} "
          f"H[2]={H[2]:.1f} H[5]={H[5]:.1f} H[mid]={H[g.M // 2]:.2f} [{time.time() - t0:.0f}s]", flush=True)
    return c2, H, g


if __name__ == "__main__":
    rhos = [27 / 32, 14 / 32, 5 / 32]
    evaluate("uniform 32", kn.uniform_grid(32), rhos)
    evaluate("uniform 64", kn.uniform_grid(64), rhos)
    for eps, K in [(0.25, 6), (0.25, 10), (0.25, 16), (0.125, 10), (0.125, 20), (0.125, 30)]:
        evaluate(f"rel eps={eps} K={K}", rel_grid(32, eps, K), rhos)
    for eps, K in [(0.25, 6), (0.125, 20)]:
        evaluate(f"rel M=64 eps={eps} K={K}", rel_grid(64, eps, K), rhos)
