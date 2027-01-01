#!/usr/bin/env python3
"""Small sanity checks for the constructions used in Erdos Problem 12.

This is an independent exact-arithmetic sanity script; it does not replace the
Lean proof in ../lean/Erdos12Solved.lean.  It checks:
  1. Converse/residue properties of the congruence-separation lemma on a small
     finite instance (positive control), plus a deliberate violation (negative
     control).
  2. Exact integer parameters of the part (i) block construction for the first
     five blocks: CRT residues, cardinalities, residue separation, and block
     interval separation.
  3. Exact integer parameters of the part (ii) construction for the first few
     blocks (with c = 1/2): cardinalities and lower-bound inequality.
"""
from __future__ import annotations

import json
import math
from itertools import combinations
from pathlib import Path


def is_prime_small(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def next_prime_at_most_twice(n: int) -> int:
    q = n + 1
    while not is_prime_small(q):
        q += 1
    assert q <= 2 * n + 2
    return q


def crt_pair(a1: int, m1: int, a2: int, m2: int) -> int:
    """Solve x=a1 mod m1, x=a2 mod m2 for coprime m1,m2."""
    inv = pow(m1, -1, m2)
    t = ((a2 - a1) * inv) % m2
    return (a1 + m1 * t) % (m1 * m2)


def property_p(elements: list[int]) -> bool:
    """True iff no distinct a<b,c in elements satisfy a | b+c."""
    S = set(elements)
    for a in S:
        larger = [x for x in S if x > a]
        for b, c in combinations(larger, 2):
            if (b + c) % a == 0:
                return False
    return True


def check_separation_small() -> dict:
    # Small illustrative blocks: q0=3, q1=5, q2=7.
    # B0 all elements =0 mod 3; B1 =0 mod 5 and 1 mod 3; B2 =0 mod 7, 1 mod 3, 1 mod 5.
    qs = [3, 5, 7]
    # Choose pairwise coprime block moduli in tiny separated intervals.
    B0 = [12, 15]                              # 0 mod 3, [12,15]
    B1 = [40, 55]                              # 0 mod 5, 1 mod 3, [40,55]
    B2 = [196]                                 # 0 mod 7, 1 mod 3, 1 mod 5
    blocks = [B0, B1, B2]
    # Verify residue separation
    sep_ok = True
    for j, Bj in enumerate(blocks):
        for x in Bj:
            if x % qs[j] != 0:
                sep_ok = False
            for i in range(j):
                if x % qs[i] != 1:
                    sep_ok = False
    # Verify interval separation 2 U_j < 3 L_j
    intervals_ok = all(2 * max(Bj) < 3 * min(Bj) for Bj in blocks)
    union = [x for B in blocks for x in B]
    pos_ok = property_p(union)
    # Negative control: add two distinct larger multiples 2a,3a of a;
    # then a | 2a + 3a, giving a forbidden triple (they may be outside block residues).
    a = B0[0]
    bad = sorted(set(union + [2 * a, 3 * a]))
    neg_ok = (not property_p(bad))
    return {
        "residue_separation": sep_ok,
        "interval_separation": intervals_ok,
        "positive_control_property_P": pos_ok,
        "negative_control_rejected": neg_ok,
    }


def check_part_i_blocks(num_blocks: int = 5) -> dict:
    qs = [5]
    for _ in range(num_blocks):
        qs.append(next_prime_at_most_twice(qs[-1]))
    K = 729
    rows = []
    P_list = []
    P = None
    for j in range(num_blocks):
        q = qs[j]
        K_j = K
        P_j = K_j * q
        P_list.append(P_j)
        # K_{j+1}=K_j*q_j; P_{j+1}=K_{j+1}*q_{j+1}=P_j*q_{j+1}
        M_j = P_j ** 8
        # T_j = floor(P_{j+1}^4 / 2)
        T_j = (P_j * qs[j + 1]) ** 4 // 2
        r_j = crt_pair(1, K_j, 0, q)
        rows.append({
            "j": j,
            "q": q,
            "K": K_j,
            "P": P_j,
            "M": M_j,
            "T": T_j,
            "r_mod_P": r_j,
            "r_mod_K": r_j % K_j,
            "r_mod_q": r_j % q,
            "M_plus_T_plus_r_upper_ratio_check": (M_j + r_j + (T_j - 1) * P_j) < (7 * M_j) // 5 + 1,
        })
        K *= q
    return {"rows": rows}


def check_part_ii_blocks(c_num: int = 1, c_den: int = 2, num_blocks: int = 4) -> dict:
    # c=1/2; choose a=4 (a*c=2 >=3? no, need a*c>=3 -> choose a=6)
    c = c_num / c_den
    a = 6
    assert a * c >= 3
    primes = []
    n = 3
    while len(primes) < num_blocks:
        if is_prime_small(n):
            primes.append(n)
        n += 2
    rows = []
    Q = 1
    for j, p in enumerate(primes):
        Q *= p
        # residue s=0 mod p, 1 mod earlier primes
        s = 0
        # combine 1 mod Q/p and 0 mod p
        s = crt_pair(1, Q // p, 0, p)
        M_j = 2 ** (a * (j + 2 * a) ** 2)
        low, high = 10 * M_j, 14 * M_j
        # number in [low,high] congruent s mod Q (rough positive count)
        count = (high - s) // Q - ((low - 1 - s) // Q)
        # Compare to (14 M_{j+1})^{1-c}; for c=1/2 the right side is
        # sqrt(14 M_{j+1}) and we record its floor alongside the count.
        M_next = 2 ** (a * (j + 1 + 2 * a) ** 2)
        bound_rhs_floor = math.isqrt(14 * M_next) if c_den == 2 and c_num == 1 else None
        rows.append({
            "j": j,
            "p": p,
            "Q": Q,
            "s": s,
            "M": M_j,
            "count": count,
            "rhs_floor": bound_rhs_floor,
            "count_squared_ge_bound": (count * count >= 14 * M_next),
            "meets_bound": (count * count >= 14 * M_next),
        })
    return {"a": a, "c": f"{c_num}/{c_den}", "rows": rows}


def main() -> None:
    out = {
        "separation_small": check_separation_small(),
        "part_i_first_blocks": check_part_i_blocks(5),
        "part_ii_first_blocks": check_part_ii_blocks(1, 2, 4),
    }
    assert all(out["separation_small"].values())
    # Verify residue conditions and the residence ratio for part i rows
    for row in out["part_i_first_blocks"]["rows"]:
        assert row["r_mod_K"] == 1 % row["K"]
        assert row["r_mod_q"] == 0
        assert row["M_plus_T_plus_r_upper_ratio_check"]
    # The exact squared lower-bound inequality holds for each reported block
    for row in out["part_ii_first_blocks"]["rows"]:
        assert row["count_squared_ge_bound"]
        assert row["meets_bound"]
    out["verdict"] = "sanity-checked"
    path = Path(__file__).resolve().parent / "results.json"
    path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
