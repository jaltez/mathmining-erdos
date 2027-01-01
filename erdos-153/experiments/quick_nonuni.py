"""Focused evaluation of endpoint-refined grids at fixed band radii (from the uniform optimum)."""
import sys
import time

import numpy as np

sys.path.insert(0, ".")
import kernel_opt_nonuni as kn  # noqa: E402

rhos = [27 / 32, 14 / 32, 5 / 32]
grids = [("uniform 32", kn.uniform_grid(32)), ("uniform 64", kn.uniform_grid(64)),
         ("refined 32x3", kn.refined_grid(32, 3)), ("refined 32x5", kn.refined_grid(32, 5)),
         ("refined 32x8", kn.refined_grid(32, 8)), ("refined 16x5", kn.refined_grid(16, 5)),
         ("refined 16x8", kn.refined_grid(16, 8)), ("refined 8x6", kn.refined_grid(8, 6))]
if len(sys.argv) > 1:
    sel = set(sys.argv[1:])
    grids = [g for g in grids if any(s in g[0] for s in sel)]
for name, cuts in grids:
    g = kn.Grid(cuts, W=3)
    t0 = time.time()
    step = 0.08 * g.M / 32
    c, H, J, sg = kn.ascent(g, rhos, iters=3000, step=step)
    c2, H, J, sg = kn.ascent(g, rhos, H0=H, iters=3000, step=step / 3)
    print(f"{name:14s} bins={g.M:3d} C={c2:.5f} sigma={sg:.2f} H[0]={H[0]:.1f} H[1]={H[1]:.1f} "
          f"H[2]={H[2]:.1f} H[mid]={H[g.M // 2]:.2f} cuts[:4]={np.round(g.c[:4], 5).tolist()} "
          f"[{time.time() - t0:.0f}s]", flush=True)
