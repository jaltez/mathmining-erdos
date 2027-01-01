#!/usr/bin/env python3
"""
Independent from-scratch verifier for the Erdős Problem #153 partial result
(Lean 4 universal lower bound `liminf f(n) >= 28.19`, problems/erdos-153/lean/Erdos153.lean,
256-bin step kernel, height table scaled by 100).

Standard library only; exact arithmetic via fractions.Fraction (the single floating-point
cross-check is labelled as such).  Shares no code with experiments/.

Stages
------
self-test  : positive controls (valid certificate / valid identities accepted on real Sidon sets)
             and negative controls (corrupted certificate, non-Sidon set, too-small threshold rejected).
verify     : (1) parse the integer certificate tables and constants OUT OF THE LEAN SOURCE and
             re-verify every certificate inequality in exact arithmetic;
             (2) independent recomputation by a distinct method: power-iteration spectral bound
             lambda_max(M) <= R (the Schur test implies it; a mis-verified row would break it);
             (3) exact replay of the final numeric chain of `Q_ge_2819_of_small_diam` at n = 10^36;
             (4) structural identities of the lemmas on concrete Sidon sets.

Usage: python3 check.py [--self-test] [--verify]     (writes verify/report.json)
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "Erdos153.lean"
M = 256
S = 100  # height-table scaling: H_p = H_num[p] / 100, K_p = K_100[p] / 100


# ---------------------------------------------------------------------------
# 1. Certificate extraction from the Lean source
# ---------------------------------------------------------------------------
def _parse_nested_table(text: str, defname: str) -> list[int]:
    """Parse `def <defname> (p : Fin 256) : ℕ := let i := p.1` followed by a balanced binary tree of
    `if i < n then ... else ...` (leaves = the table entries).  The tree is *evaluated* recursively
    (exactly Lean's `if` semantics), not read off as a list of literals."""
    m = re.search(rf"def {defname} \(p : Fin {M}\) : ℕ :=\n  let i := p\.1\n((?:.*\n)*?)(?:\n|def |lemma |/--)", text)
    if not m:
        raise ValueError(f"could not find table {defname} in Lean source")
    lines = m.group(1).split("\n")
    pos = 0

    def rec(indent: int):
        nonlocal pos
        line = lines[pos]
        if not line.startswith(" " * indent) or line.strip() == "":
            raise ValueError(f"table {defname}: malformed nesting at {line!r}")
        mm = re.match(r"\s*if i < (\d+) then$", line)
        if mm:
            pos += 1
            lo = rec(indent + 2)
            if not lines[pos].strip().startswith("else"):
                raise ValueError(f"table {defname}: missing else")
            pos += 1
            hi = rec(indent + 2)
            return (int(mm.group(1)), lo, hi)
        pos += 1
        return int(line.strip())

    tree = rec(2)

    def ev(t, i):
        while isinstance(t, tuple):
            t = t[1] if i < t[0] else t[2]
        return t
    if pos != len([l for l in lines if l.strip()]):
        raise ValueError(f"table {defname}: trailing lines")
    return [ev(tree, i) for i in range(M)]


def _parse_int(text: str, pattern: str) -> int:
    m = re.search(pattern, text)
    if not m:
        raise ValueError(f"constant not found: {pattern}")
    return int(m.group(1))


def _parse_B(text: str) -> list[tuple[int, int]]:
    """Parse `def B_int (i j : Fin 256) : ℕ := ... (if d ≤ N then w else 0) + ...` -> [(N, w), ...]."""
    m = re.search(r"def B_int \(i j : Fin 256\) : ℕ :=\n((?:.|\n)*?)\n\n", text)
    if not m:
        raise ValueError("could not find def B_int")
    return [(int(n), int(w)) for n, w in re.findall(r"if d ≤ (\d+) then (\d+) else 0", m.group(1))]


def lean_certificate() -> dict:
    src = LEAN.read_text(encoding="utf-8")
    cert = {
        "H_num": _parse_nested_table(src, "H_num"),
        "j_int": _parse_nested_table(src, "j_int"),
        "W_int": _parse_nested_table(src, "W_int"),
        "R": _parse_int(src, r"def R_256_100 : ℕ := (\d+)"),
        "shift": _parse_int(src, r"def M_100 \(i j : Fin 256\) : ℕ :=\s*K_100 \(p_idx i j\) \+ (\d+) - 100 \* B_int i j"),
        "b_radii": [int(x) for x in re.findall(r"let R\d : ℤ := min \(D : ℤ\) \(\((\d+) \* D / 256 \+ 5 : ℕ\) : ℤ\)", src)],
        "b_thresholds": _parse_B(src),
        "p_idx_fold": re.search(r"def p_idx \(i j : Fin 256\) : Fin 256 :=\s*⟨min \(i\.1 \+ j\.1\) \((\d+) - \(i\.1 \+ j\.1\)\)", src).group(1) == "510",
        "n_threshold_exp": _parse_int(src, r"(?s)theorem erdos_153_universal_ge_\d+_explicit.*?\(hn : 10 \^ (\d+) ≤ A\.card\)"),
        "final_C_num": _parse_int(src, r"have hgap_main :\s*\((\d+) / 100 : ℝ\) -"),
        "final_R_div": _parse_int(src, r"(?s)have hgap_main :.*?\(\(R_256_100 : ℝ\) / (\d+)\) \* \(\d+ /"),
        "final_err": _parse_int(src, r"(?s)have hgap_main :.*?\(\(R_256_100 : ℝ\) / \d+\) \* \((\d+) /"),
        "final_K0_num": re.search(r"have hK0_val : .*?= (\d+\.\d+) := by", src).group(1),
        "final_lin": re.search(r"\(2 \* \(\(\(n : ℝ\) \+ 2\) \* \d+\.\d+ \+ (6) \* \(n : ℝ\) \+ (50)\)\)", src) is not None,
        "final_target_num": _parse_int(src, r"have h2502 : \((\d+) / 100 : ℝ\) ≤ \(2 / \(n : ℝ\) \^ 2\) \* gapSqSum S"),
        "split": _parse_int(src, r"(?:lemma|theorem) cert_R_eq : 8 \* \(∑ p : Fin 256, H_num p\) = R_256_100 \+ (\d+)"),
        "bin_fold": re.search(r"def bin256 \(D a : ℕ\) : Fin 256 := ⟨min (255) \((256) \* a / D\)", src) is not None,
        "headline": _parse_int(src, r"theorem erdos_153_universal_ge_(\d+)_explicit"),
    }
    return cert


# ---------------------------------------------------------------------------
# 2. Exact certificate verification (row-wise Schur test + AM-GM test vectors)
# ---------------------------------------------------------------------------
def e4(d: int) -> int:
    return (4 - d) * (5 - d) if d < 4 else 0


def build_certificate(H, J, W, C_100, radii, thresholds):
    """Return (K, B, Mpq) exactly as the Lean definitions K_100, B_int, p_idx, M_100."""
    K = [2 * J[p] * H[p] - S * J[p] * J[p] for p in range(M)]
    B = [[sum(w if abs(i - j) <= t else 0 for t, w in thresholds) for j in range(M)] for i in range(M)]
    Pq = [[min(i + j, 2 * M - 2 - (i + j)) for j in range(M)] for i in range(M)]
    Mpq = [[(100 // S) * K[Pq[i][j]] + C_100 - 100 * B[i][j] for j in range(M)] for i in range(M)]
    return K, B, Pq, Mpq


def verify_certificate_exact(H, J, W, R, C_100, radii, thresholds, d_max=3000, split=None):
    """Exact verification of every integer inequality the Lean kernel checks by `decide`
    (cert_H_ge_450, cert_H_antitone, cert_K_antitone, cert_K_ge_2000, cert_j_opt, cert_W_pos,
    cert_B_le_12, cert_R_eq, cert_schur_rows) and of `pointwise_gap_quad` for d <= d_max."""
    errs = []
    if not (len(H) == len(J) == len(W) == M and len(radii) == 3 and len(thresholds) == 3):
        return False, ["shape"], {}
    if any(h < 450 for h in H):
        errs.append("H_num < 450 somewhere")
    if any(H[p] < H[p + 1] for p in range(M - 1)):
        errs.append("H_num not antitone")
    if any(abs(2 * H[p] - 200 * J[p]) > 100 for p in range(M)):
        errs.append("j_int not the nearest integer to H")
    if any(w <= 0 for w in W) or any(W[i] != W[M - 1 - i] for i in range(M)):
        errs.append("W_int not positive/symmetric")
    if [t + 1 for t, _ in thresholds] != radii or [w for _, w in thresholds] != [4, 4, 4]:
        errs.append("band thresholds inconsistent with radii (B_int vs R_l)")
    if split is None:
        split = 200 * sum((l + 1) * k for l, k in enumerate(radii))
    K, B, Pq, Mpq = build_certificate(H, J, W, C_100, radii, thresholds)
    if any(k < 2000 for k in K):
        errs.append("K_100 < 2000")
    if any(K[p] < K[p + 1] for p in range(M - 1)):
        errs.append("K_100 not antitone")
    if any(J[p] < 4 for p in range(M)):
        errs.append("j_int < 4 (envelope needs integer roots >= 4)")
    if any(b > 12 for row in B for b in row):
        errs.append("B_int > 12")
    if any(Mpq[i][j] != Mpq[j][i] for i in range(M) for j in range(M)):
        errs.append("M_100 not symmetric")
    # pointwise_gap_quad: d^2 >= 2 (H/100) d - K/100 + e4(d)  <=>  100 d^2 >= 2 H d - K + 100 e4(d)
    for p in range(M):
        Hp, Kp = H[p], K[p]
        for d in range(1, d_max + 1):
            if 100 * d * d < 2 * Hp * d - Kp + 100 * e4(d):
                errs.append(f"pointwise_gap_quad fails at p={p}, d={d}")
                break
    # cert_R_eq : 8 ΣH_num = R + 200 Σ_l l k_l  (exact integers, exactly the Lean statement)
    if 8 * sum(H) != R + split:
        errs.append("cert_R_eq fails (R mismatch)")
    min_slack = None
    for i in range(M):
        lhs = sum(Mpq[i][j] * W[j] for j in range(M))
        slack = R * W[i] - lhs
        min_slack = slack if min_slack is None else min(min_slack, slack)
        if slack < 0:
            errs.append(f"Schur row {i} fails")
    # AM-GM consequence c^T M c <= R c.c on exact integer test vectors (homogeneous of degree 2)
    test_vecs = []
    test_vecs.append([w for w in W])                                 # c = W
    test_vecs.append([1] * M)                                        # uniform
    test_vecs.append([1 if k % 2 == 0 else -1 for k in range(M)])    # alternating
    test_vecs += [[1 if k == i or k == M - 1 - i else 0 for k in range(M)] for i in (0, 1, 2, 7, 31, 127)]
    test_vecs += [[(k + 1) for k in range(M)], [M - k for k in range(M)]]
    worst = Fraction(0)
    for c in test_vecs:
        num = sum(Mpq[i][j] * c[i] * c[j] for i in range(M) for j in range(M) if c[i] and c[j])
        den = sum(ci * ci for ci in c)
        if num > R * den:
            errs.append("AM-GM consequence violated on a test vector")
            break
        worst = max(worst, Fraction(num, den))
    for i in range(M):
        if Mpq[i][i] > R:
            errs.append(f"diagonal M[{i}][{i}] > R")
            break
    info = {
        "K_100": K[:4] + ["..."], "sum_H_num": sum(H), "R": R, "R_over_25600_exact": str(Fraction(R, 25600)),
        "min_row_slack": str(min_slack), "max_test_quotient_over_R": float(worst / R),
        "C": str(Fraction(C_100, 100)), "R_over_25600": str(Fraction(R, 25600)),
        "pointwise_gap_quad_checked_d_up_to": d_max,
    }
    return not errs, errs, info


def spectral_cross_check(H, J, W, C_100, radii, thresholds, R, iters=20000):
    """Distinct method (floating point): power iteration for lambda_max of the symmetric M.
    The Schur certificate implies c^T M c <= R |c|^2 for all c, i.e. lambda_max(M) <= R."""
    _, _, _, Mpq = build_certificate(H, J, W, C_100, radii, thresholds)
    v = [1.0 / math.sqrt(M)] * M
    lam = 0.0
    for _ in range(iters):
        w = [sum(Mpq[i][j] * v[j] for j in range(M)) for i in range(M)]
        nrm = math.sqrt(sum(x * x for x in w))
        v = [x / nrm for x in w]
        lam_new = sum(v[i] * sum(Mpq[i][j] * v[j] for j in range(M)) for i in range(M))
        if abs(lam_new - lam) < 1e-9 * abs(lam_new):
            lam = lam_new
            break
        lam = lam_new
    rayleigh_W = sum(W[i] * sum(Mpq[i][j] * W[j] for j in range(M)) for i in range(M)) / sum(w * w for w in W)
    return {"lambda_max_float": lam, "R": R, "lambda_max_over_R": lam / R,
            "rayleigh_W_float": rayleigh_W, "schur_consistent": lam <= R * (1 + 1e-9)}


# ---------------------------------------------------------------------------
# 3. Exact replay of the final numeric chain (Q_ge_2819_of_small_diam, n >= 10^36)
# ---------------------------------------------------------------------------
def iroot4(n: int) -> int:
    """Exact integer fourth root floor(n^(1/4)) by bisection (no floating point)."""
    lo, hi = 0, 1
    while hi ** 4 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 4 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def final_chain_exact(n: int, R: int, C_num: int, K0_num: int, target_num: int, headline: int,
                      err_const: int = 28000, r_div: int = 25600, fourth_root: int | None = None):
    """Replay:  (n+1)/n * Q >= C - (R/r_div)*(err_const/n^{1/4}) - 2((n+2)K0 + 6n + 50)/n^2  >= target
    and  target * n/(n+1) >= headline/100.   All exact (integer fourth root)."""
    C = Fraction(C_num, 100)
    r4 = fourth_root if fourth_root is not None else iroot4(n)
    herr1 = Fraction(R, r_div) * Fraction(err_const, r4)
    # herr2 = 2((n+2)K0 + 6n + 50)/n^2 with K0 = K0_num/100, scaled by 100 to stay integral
    herr2 = Fraction(2 * (n + 2) * K0_num + 1200 * n + 10000, 100 * n * n)
    bound = C - herr1 - herr2
    T = Fraction(target_num, 100)
    final = T * Fraction(n, n + 1)
    return {
        "n": n, "n_fourth_root_used": r4, "herr1": str(herr1), "herr2": str(herr2),
        "herr1_le_1pct": herr1 <= Fraction(1, 100), "herr2_le_1pct": herr2 <= Fraction(1, 100),
        "bound_ge_target": bound >= T, "final_ge_headline": final >= Fraction(headline, 100),
        "Q_lower_bound_exact": str(final), "Q_lower_bound_float": float(final),
        "ok": herr1 <= Fraction(1, 100) and herr2 <= Fraction(1, 100) and bound >= T
              and final >= Fraction(headline, 100),
    }


# ---------------------------------------------------------------------------
# 4. Concrete Sidon sets: structural identities of the lemmas
# ---------------------------------------------------------------------------
def is_sidon(A) -> bool:
    A = sorted(set(A))
    seen = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = A[i] + A[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def erdos_turan(p):
    return sorted(2 * p * x + (x * x) % p for x in range(p))


def ruzsa_set(p, g):
    A, val = [], 1
    for k in range(1, p):
        val = (val * g) % p
        t = (k - val) % p
        A.append(k + t * (p - 1))
    return sorted(A)


def window_counts_sq(A0, D, L):
    """∑_j w_j^2 with w_j = |{a : a <= j < a+L}|, via a difference array (independent of the Lean proof)."""
    arr = [0] * (D + L + 1)
    for a in A0:
        arr[a] += 1
        arr[a + L] -= 1
    cur = tot = 0
    for j in range(D + L):
        cur += arr[j]
        tot += cur * cur
    return tot


def check_concrete(name, A, cert_tables):
    """Every hypothesis-free identity of the Lean file on a concrete Sidon set (exact)."""
    A = sorted(set(A))
    n = len(A)
    assert is_sidon(A), f"{name}: not Sidon"
    a_min = A[0]
    A0 = [a - a_min for a in A]
    D = A0[-1]
    S = sorted({a + b for i, a in enumerate(A0) for b in A0[i:]})
    t = len(S)
    assert t == n * (n + 1) // 2, f"{name}: |A+A| != n(n+1)/2"
    gaps = [S[r + 1] - S[r] for r in range(t - 1)]
    G = sum(g * g for g in gaps)
    Q = Fraction(G, t)
    out = {"name": name, "n": n, "D": D, "Q_exact": f"{Q.numerator}/{Q.denominator}", "Q_float": round(float(Q), 6)}

    # cauchy_schwarz_diam_lower : 4D^2/(t(t-1)) <= Q
    assert Fraction(4 * D * D, t * (t - 1)) <= Q, f"{name}: Cauchy-Schwarz"
    out["cs_lower"] = round(float(Fraction(4 * D * D, t * (t - 1))), 4)

    # two_endpoint_shell_bound on the dyadic partition + dyadic_two_endpoint_bound
    K = max(1, int(math.floor(math.log2(n))))
    if 2 ** (K - 1) <= n:
        xs = [Fraction(0)] + [Fraction(D, 2 ** (K - k)) for k in range(1, K + 1)]
        shell = Fraction(0)
        dyadic = Fraction(0)
        for k in range(1, K + 1):
            w = xs[k] - xs[k - 1]
            nl = sum(1 for a in A0 if Fraction(a) < xs[k])
            nr = sum(1 for a in A0 if Fraction(D - a) < xs[k])
            shell += w * w / Fraction(nl * (nl + 1) // 2 + 1) + w * w / Fraction(nr * (nr + 1) // 2 + 1)
        for j in range(K):
            th, sc = Fraction(D, 2 ** j), Fraction(n, 2 ** j)
            rl = Fraction(sum(1 for a in A0 if Fraction(a) < th)) / sc
            rr = Fraction(sum(1 for a in A0 if Fraction(D - a) < th)) / sc
            dyadic += 1 / (rl * rl + 2) + 1 / (rr * rr + 2)
        assert shell <= G, f"{name}: two_endpoint_shell_bound"
        assert Fraction(D * D, 4 * t * n * n) * dyadic <= Q, f"{name}: dyadic_two_endpoint_bound"
        out["shell_Q_lower"] = round(float(shell / t), 4)
        out["dyadic_Q_lower"] = round(float(Fraction(D * D, 4 * t * n * n) * dyadic), 4)

    # sliding_window_l2 for several L
    ratios = []
    for L in {1, 2, n // 3 + 1, n * math.isqrt(n)}:
        ws = window_counts_sq(A0, D, L)
        assert ws <= L * L + n * L, f"{name}: sliding_window_l2 L={L}"
        ratios.append(round(ws / (L * L + n * L), 4))
    out["sliding_L2_ratios"] = ratios

    # four_site_lag_le  P_E(h) <= 4 P_S(h) ; gap_e4_ge_four_site ; window_Y_falling_fact identity
    Sset = set(S)
    E = {a - b for a in A0 for b in A0 if a != b}
    PS = [sum(1 for s in Sset if s + h in Sset) for h in (1, 2, 3)]
    PE = [sum(1 for e in E if e + h in E) for h in (1, 2, 3)]
    assert all(PE[h] <= 4 * PS[h] for h in range(3)), f"{name}: four_site_lag_le"
    e4sum = sum(e4(g) for g in gaps)
    assert e4sum >= 2 * (3 * PS[0] + 2 * PS[1] + PS[2]), f"{name}: gap_e4_ge_four_site"
    # Y(u) = |E ∩ [u, u+3]| via binary search on the sorted difference set (independent of the
    # Lean proof, which counts ordered pairs); U = Icc (-D-3) D exactly as in window_Y_falling_fact
    import bisect
    Es = sorted(E)

    def Y(u):
        return bisect.bisect_right(Es, u + 3) - bisect.bisect_left(Es, u)

    lhs = sum(Y(u) * (Y(u) - 1) for u in range(-D - 3, D + 1))
    assert lhs == 2 * (3 * PE[0] + 2 * PE[1] + PE[2]), f"{name}: window_Y_falling_fact"
    out["PE_123"] = PE
    out["4PS_123"] = [4 * x for x in PS]

    # schur_amgm_256 on the ACTUAL bin vector of this set: Σ M_ij c_i c_j <= R Σ c_i^2
    H, J, W, R, C100, radii, thr = cert_tables
    _, _, _, Mpq = build_certificate(H, J, W, C100, radii, thr)
    bins = [min(M - 1, M * a // D) if D > 0 else 0 for a in A0]
    cnt = [0] * M
    for b in bins:
        cnt[b] += 1
    c = [Fraction(x, n) for x in cnt]
    num = sum(Mpq[i][j] * c[i] * c[j] for i in range(M) for j in range(M))
    den = sum(ci * ci for ci in c)
    assert num <= R * den, f"{name}: schur_amgm_256 violated on actual bins"
    out["schur_quotient_float"] = round(float(num / den), 3) if den else None
    return out


# ---------------------------------------------------------------------------
# 5. Driver
# ---------------------------------------------------------------------------
def run_self_test() -> tuple[bool, dict]:
    cert = lean_certificate()
    H, J, W, R, C100, radii, thr, split = (cert["H_num"], cert["j_int"], cert["W_int"], cert["R"],
                                           cert["shift"], cert["b_radii"], cert["b_thresholds"], cert["split"])
    tables = (H, J, W, R, C100, radii, thr)
    ok_cert, errs, _ = verify_certificate_exact(H, J, W, R, C100, radii, thr, split=split)
    min14 = [0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129]
    try:
        res14 = check_concrete("exact_minimizer_n14", min14, tables)
        pos_sets = res14["Q_exact"] == "338/35"
    except AssertionError as exc:
        pos_sets = False
    K0 = 2 * J[0] * H[0] - S * J[0] * J[0]
    head, n_exp = cert["headline"], cert["n_threshold_exp"]
    # Negative controls: each MUST be rejected
    badJ = list(J); badJ[0] -= 2
    neg1 = not verify_certificate_exact(H, badJ, W, R, C100, radii, thr, split=split)[0]
    badW = list(W); badW[0] = badW[M - 1] = 0
    neg2 = not verify_certificate_exact(H, J, badW, R, C100, radii, thr, split=split)[0]
    neg3 = not verify_certificate_exact(H, J, W, R + 1, C100, radii, thr, split=split)[0]        # R+1 breaks cert_R_eq
    neg3b = not verify_certificate_exact(H, J, W, R, C100, radii, thr, split=split + 8)[0]       # wrong split fails
    neg3c = not verify_certificate_exact(H, J, W, R - 100000, C100, radii, thr, split=split)[0]  # infeasible R fails rows
    neg4 = not verify_certificate_exact(H, J, W, R, C100 + 100, radii, thr, split=split)[0]      # infeasible shift +1.00
    neg4b = not verify_certificate_exact(H, J, W, R, C100, [r + 1 for r in radii], thr, split=split)[0]  # radii/threshold mismatch
    neg5 = not is_sidon([0, 1, 2, 3])
    neg6 = not final_chain_exact(10 ** 16, R, C100, K0, C100 - 2, head, cert["final_err"], cert["final_R_div"])["ok"]
    neg7 = not final_chain_exact(10 ** n_exp, R, C100, K0, C100 - 2, head, cert["final_err"], cert["final_R_div"],
                                 fourth_root=10 ** 6)["ok"]  # wrong 4th root -> chain fails
    neg8 = not final_chain_exact(10 ** n_exp, R, C100, K0, C100 + 2, head, cert["final_err"], cert["final_R_div"])["ok"]  # target too high
    pos_chain = final_chain_exact(10 ** n_exp, R, C100, K0, C100 - 2, head, cert["final_err"], cert["final_R_div"])
    pos = ok_cert and pos_sets and pos_chain["ok"]
    neg = neg1 and neg2 and neg3 and neg3b and neg3c and neg4 and neg4b and neg5 and neg6 and neg7 and neg8
    return pos and neg, {
        "positive_controls": {"certificate_exact": ok_cert, "minimizer_n14_identities": pos_sets,
                              f"final_chain_at_1e{n_exp}": pos_chain["ok"], "certificate_errors": errs[:5]},
        "negative_controls": {"corrupted_j_int_rejected": neg1, "zero_weight_rejected": neg2,
                              "R_plus_1_rejected": neg3, "wrong_split_rejected": neg3b, "infeasible_R_rejected": neg3c,
                              "infeasible_shift_rejected": neg4, "radii_threshold_mismatch_rejected": neg4b,
                              "non_sidon_rejected": neg5, "threshold_1e16_rejected": neg6,
                              "wrong_fourth_root_rejected": neg7, "target_too_high_rejected": neg8},
        "positive_control_passed": pos, "negative_controls_passed": neg,
    }


def run_verify() -> tuple[bool, dict]:
    cert = lean_certificate()
    H, J, W, R, C100, radii, thr, split = (cert["H_num"], cert["j_int"], cert["W_int"], cert["R"],
                                           cert["shift"], cert["b_radii"], cert["b_thresholds"], cert["split"])
    tables = (H, J, W, R, C100, radii, thr)
    checks = {}
    checks["parsed_from_lean"] = {"H_num_head": H[:6], "j_int_head": J[:6], "W_int_head": W[:4],
                                  "R": R, "shift": C100, "b_radii": radii, "b_thresholds": thr,
                                  "p_idx_fold_510": cert["p_idx_fold"], "bin_fold_256": cert["bin_fold"],
                                  "n_threshold_exp": cert["n_threshold_exp"], "headline": cert["headline"],
                                  "final_C_num": cert["final_C_num"], "final_R_div": cert["final_R_div"],
                                  "final_err": cert["final_err"], "final_K0": cert["final_K0_num"],
                                  "final_linear_terms_present": cert["final_lin"],
                                  "final_target_num": cert["final_target_num"], "split": split}
    # consistency of the parsed constants with the hard-coded structure of the Lean proof
    assert cert["final_C_num"] == C100 and cert["final_R_div"] == 100 * M and cert["p_idx_fold"] and cert["bin_fold"], "parsed constants inconsistent"
    assert cert["n_threshold_exp"] == 36 and cert["final_lin"] and cert["final_target_num"] == C100 - 2, "parsed final chain inconsistent"
    assert cert["headline"] == C100 - 3, "headline (shift-3)/100 inconsistent with shift"
    ok_cert, errs, cert_info = verify_certificate_exact(H, J, W, R, C100, radii, thr, split=split)
    assert ok_cert, errs
    K = [2 * J[p] * H[p] - S * J[p] * J[p] for p in range(M)]
    # the Lean literal 3542.4 = K_100(0)/100 ; we parsed it as a decimal string, compare exactly
    k0_dec = cert["final_K0_num"]
    assert Fraction(k0_dec) == Fraction(K[0], 100), f"hK0_val constant {k0_dec} != K_100(0)/100 = {K[0] / 100}"
    assert split == 200 * sum((l + 1) * k for l, k in enumerate(radii)), "cert_R_eq split constant"
    checks["certificate_exact"] = cert_info
    spec = spectral_cross_check(H, J, W, C100, radii, thr, R)
    assert spec["schur_consistent"], spec
    checks["spectral_cross_check_float"] = spec
    # hR_eq_r identity: 4/256 * ΣH/100 - (2*Σlk)/256/2 == (1/2)(R/25600)  (D > 0 cancels)
    sumlk = sum((l + 1) * k for l, k in enumerate(radii))
    lhs = Fraction(4, M) * Fraction(sum(H), S) - Fraction(sumlk, M)
    assert lhs == Fraction(1, 2) * Fraction(R, 100 * M), "hR_eq_r identity"
    checks["hR_eq_r_identity_exact"] = True
    # the kappa-coefficient of the main inequality vanishes exactly: 8ΣH - 2Σlk - R/100 == 0
    assert Fraction(8 * sum(H), S) - 2 * sumlk == Fraction(R, 100), "kappa-coefficient not zero"
    # final chain at the exact threshold, with the exact fourth root 10^9 used in Lean
    n = 10 ** cert["n_threshold_exp"]
    chain = final_chain_exact(n, R, C100, K[0], C100 - 2, cert["headline"], cert["final_err"], cert["final_R_div"],
                              fourth_root=iroot4(n))
    assert chain["ok"] and iroot4(n) == 10 ** 9, chain
    t = Fraction(n * (n + 1), 2)
    assert Fraction(2 * t, n * n) == Fraction(n + 1, n), "gapSqSum/Q conversion"
    checks["final_chain_at_1e36"] = chain
    sets = [("exact_minimizer_n14", [0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129])]
    sets += [(f"erdos_turan_p{p}", erdos_turan(p)) for p in (17, 37, 73, 257, 1009)]
    sets += [(f"ruzsa_p{p}", ruzsa_set(p, g)) for p, g in ((17, 3), (37, 2), (73, 5), (257, 3), (1013, 3))]
    checks["concrete_sidon_sets"] = [check_concrete(nm, A, tables) for nm, A in sets]
    checks["note_small_n"] = "Q(A_14) = 338/35 < 28.19: the bound is asymptotic (n >= 10^36), as stated."
    return True, {**checks, "independent_recomputation": True,
                  "independent_method": "power-iteration lambda_max(M) <= R (float) + exact AM-GM test vectors + exact final-chain replay"}


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent checker for Erdős #153 universal lower bound Q >= 28.19 (Lean 4, 256-bin kernel)")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()
    if not args.self_test and not args.verify:
        args.self_test = True
        args.verify = True
    try:
        st_ok, st_info = run_self_test()
    except Exception as exc:  # any crash is a rejection
        st_ok, st_info = False, {"positive_control_passed": False, "negative_controls_passed": False, "error": repr(exc)}
    if args.self_test and not st_ok:
        print(json.dumps({"verdict": "rejected", "stage": "self_test", **st_info}, indent=2))
        pathlib.Path(HERE / "report.json").write_text(json.dumps({"verdict": "rejected", "stage": "self_test", **st_info}, indent=2) + "\n")
        return 1
    if not args.verify:
        print(json.dumps({"verdict": "self_test_ok", **st_info}, indent=2))
        return 0
    try:
        ver_ok, ver_info = run_verify()
    except Exception as exc:
        ver_ok, ver_info = False, {"independent_recomputation": False, "error": repr(exc)}
    report = {
        "problem": 153,
        "verdict": "accepted" if (st_ok and ver_ok) else "rejected",
        "positive_control_passed": bool(st_info.get("positive_control_passed")),
        "negative_controls_passed": bool(st_info.get("negative_controls_passed")),
        "independent_recomputation": bool(ver_info.get("independent_recomputation")),
        "self_test": st_info,
        "verify": ver_info,
    }
    (HERE / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0 if report["verdict"] == "accepted" else 1


if __name__ == "__main__":
    raise SystemExit(main())
