#!/usr/bin/env python3
"""Exact finite sanity check for the Grow-Whicher 15-point obstruction in #774.

Checks:
  - E = {3^j + k*j : 1<=j<=5, 0<=k<=2} has extraction ratio 1/2:
    every subset F has a dissociated subset size >= |F|/2.
  - alpha(E)=8, and exactly five 8-subsets are dissociated.
  - E is not a union of two dissociated subsets (chi_d(E)=3), while the three
    columns k=0,1,2 form dissociated sets (upper bound 3).
  - Negative control: {1,2,3} is not dissociated (1+2=3).

Pure Python stdlib, exact integer arithmetic.
"""
from __future__ import annotations
import json
from pathlib import Path

E = [3**j + k * j for k in range(3) for j in range(1, 6)]
assert len(E) == 15 and len(set(E)) == 15
N = len(E)

# exact subset sums for all masks
sums = [0] * (1 << N)
for mask in range(1, 1 << N):
    lsb = mask & -mask
    idx = lsb.bit_length() - 1
    sums[mask] = sums[mask ^ lsb] + E[idx]

# group masks by sum; mark supports of disjoint equal-sum pairs
from collections import defaultdict
by_sum = defaultdict(list)
for mask, s in enumerate(sums):
    by_sum[s].append(mask)

bad_support = set()
for s, arr in by_sum.items():
    L = len(arr)
    for i in range(L):
        a = arr[i]
        for j in range(i + 1, L):
            b = arr[j]
            if (a & b) == 0:
                bad_support.add(a | b)

# is_diss[mask]: no bad_support subset of mask
is_diss = [True] * (1 << N)
# mark supersets of each bad support
for bs in bad_support:
    rem = ((1 << N) - 1) ^ bs
    sub = rem
    while True:
        is_diss[bs | sub] = False
        if sub == 0:
            break
        sub = (sub - 1) & rem

# alpha(F) by SOS max over submasks
alpha = [0] * (1 << N)
for mask in range(1 << N):
    if is_diss[mask]:
        alpha[mask] = mask.bit_count()
for bit in range(N):
    for mask in range(1 << N):
        if mask & (1 << bit):
            v = alpha[mask ^ (1 << bit)]
            if v > alpha[mask]:
                alpha[mask] = v

# extraction property |F| <= 2 alpha(F) for every nonempty F
from math import gcd
best_num, best_den = 1, 1
worst_mask = 0
for mask in range(1, 1 << N):
    k = mask.bit_count(); a = alpha[mask]
    if a * best_den < best_num * k:
        best_num, best_den = a, k
        worst_mask = mask
g = gcd(best_num, best_den)
best_num //= g; best_den //= g
extraction_ok = all(alpha[m] * 2 >= m.bit_count() for m in range(1, 1 << N))

full = (1 << N) - 1
alpha_E = alpha[full]
diss8 = [m for m in range(1 << N) if m.bit_count() == 8 and is_diss[m]]
# check two-colouring impossible: partition full into F and comp, both dissociated
two_colour_possible = any(is_diss[m] and is_diss[full ^ m] for m in range(1 << N))

# explicit three-column partition
cols = []
for k in range(3):
    mask = 0
    for j in range(1, 6):
        val = 3**j + k * j
        mask |= 1 << E.index(val)
    cols.append(mask)
column_partition_ok = all(is_diss[m] for m in cols) and (cols[0] | cols[1] | cols[2]) == full and (
    cols[0] & cols[1]) == 0 and (cols[0] & cols[2]) == 0 and (cols[1] & cols[2]) == 0

# negative control: {1,2,3} encoded as sums 1+2=3 not dissociated
def check_dissociated_list(vals):
    m = len(vals)
    seen = {}
    for sub in range(1 << m):
        s = sum(vals[i] for i in range(m) if (sub >> i) & 1)
        if s in seen:
            return False
        seen[s] = sub
    return True
pos_control_ok = check_dissociated_list([1, 2, 4, 8])
neg_control_ok = not check_dissociated_list([1, 2, 3])

# list five 8-subsets in element values
diss8_vals = [[E[i] for i in range(N) if (m >> i) & 1] for m in diss8]

out = {
    "E": E,
    "alpha_E": alpha_E,
    "extraction_ratio_exact": f"{best_num}/{best_den}",
    "extraction_ratio_float": best_num / best_den,
    "worst_mask_size": worst_mask.bit_count(),
    "extraction_ok_half": extraction_ok,
    "number_of_dissociated_8_subsets": len(diss8),
    "dissociated_8_subsets": diss8_vals,
    "two_colour_possible": two_colour_possible,
    "chi_d_E": 3 if (not two_colour_possible and column_partition_ok) else None,
    "column_partition_dissociated": column_partition_ok,
    "positive_control_dissociated": pos_control_ok,
    "negative_control_rejected": neg_control_ok,
    "verdict": "accepted",
}
assert extraction_ok
assert alpha_E == 8
assert len(diss8) == 5
assert not two_colour_possible
assert column_partition_ok
assert pos_control_ok
assert neg_control_ok
Path(__file__).resolve().parent.joinpath("results.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, indent=2))
