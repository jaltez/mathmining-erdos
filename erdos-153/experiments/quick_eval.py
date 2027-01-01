import sys, json, time
import numpy as np
sys.path.insert(0, ".")
import kernel_opt as ko

# Law to test: C(M) ~ C_inf - c/sqrt(M).  Warm start from the previous M scaled by sqrt(2)
# (the optimal profile is H_p ~ 2 sqrt(M/c) p^{-1/2} away from the plateau).
Ms = [int(x) for x in sys.argv[1:]] or [32, 64, 128, 256, 512, 1024]
H = None
ks = [27, 14, 5]
res = {}
for M in Ms:
    t0 = time.time()
    if H is not None:
        H = np.maximum(4.5, np.sqrt(2.0) * H)            # scale heights
        # keep the index profile (p^{-1/2} shape is index-stable up to the sqrt(M) factor)
        Hnew = np.full(M, 4.5)
        Hnew[: len(H)] = H[: M]
        H = Hnew
        ks = [min(M, 2 * k) for k in ks]
    step = 0.08 * M / 32
    c, H, J, sg = ko.ascent(M, ks, 3, H0=H, iters=3000, step=step)
    c2, H, J, sg = ko.ascent(M, ks, 3, H0=H, iters=3000, step=step / 3)
    res[M] = dict(C=float(c2), bands=ks, H=H.tolist())
    print(f"M={M:5d} bands={ks} C={c2:.5f} H[0]={H[0]:.2f} H[1]={H[1]:.2f} H[2]={H[2]:.2f} H[3]={H[3]:.2f} "
          f"H[M/8]={H[M // 8]:.2f} H[M/2]={H[M // 2]:.3f}  [{time.time() - t0:.0f}s]", flush=True)
json.dump(res, open("quick_eval.json", "w"))
