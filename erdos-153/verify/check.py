#!/usr/bin/env python3
"""
Independent from-scratch verifier for the Erdős Problem #153 partial result
(Lean 4 universal lower bound `liminf f(n) >= 25`, problems/erdos-153/lean/Erdos153.lean).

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
             (3) exact replay of the final numeric chain of `Q_ge_25_of_small_diam` at n = 10^32;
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
M = 32


# ---------------------------------------------------------------------------
# 1. Certificate extraction from the Lean source
# ---------------------------------------------------------------------------
def _parse_match_table(text: str, defname: str, scrut: str) -> list[int]:
    """Parse `def <defname> (p : Fin 32) : ℕ := match <scrut> with | 0 => a | 1 => b ... | _ => z`."""
    m = re.search(rf"def {defname} \(i? ?\w* ?: Fin 32\) : ℕ :=\s*match {re.escape(scrut)} with(.*?)(?:\n\n|\ndef |\nlemma )", text, re.S)
    if not m:
        raise ValueError(f"could not find table {defname} in Lean source")
    body = m.group(1)
    entries = dict((int(k), int(v)) for k, v in re.findall(r"\|\s*(\d+)\s*=>\s*(\d+)", body))
    default = re.search(r"\|\s*_\s*=>\s*(\d+)", body)
    if not default or len(entries) < 10:
        raise ValueError(f"table {defname} malformed")
    return [entries.get(i, int(default.group(1))) for i in range(M)]


def _parse_int(text: str, pattern: str) -> int:
    m = re.search(pattern, text)
    if not m:
        raise ValueError(f"constant not found: {pattern}")
    return int(m.group(1))


def _parse_B(text: str) -> list[tuple[int, int]]:
    """Parse `def B_int (i j : Fin 32) : ℕ := ... (if d ≤ N then w else 0) + ...` -> [(N, w), ...]."""
    m = re.search(r"def B_int \(i j : Fin 32\) : ℕ :=\n((?:.|\n)*?)\n\n", text)
    if not m:
        raise ValueError("could not find def B_int")
    return [(int(n), int(w)) for n, w in re.findall(r"if d ≤ (\d+) then (\d+) else 0", m.group(1))]


def lean_certificate() -> dict:
    src = LEAN.read_text(encoding="utf-8")
    cert = {
        "H_num": _parse_match_table(src, "H_num", "p.1"),
        "j_int": _parse_match_table(src, "j_int", "p.1"),
        # W_int i = T[min i (31-i)]  (symmetric fold, exactly as in the Lean definition)
        "W_int": (_wt := _parse_match_table(src, "W_int", "min i.1 (31 - i.1)")) and [_wt[min(i, 31 - i)] for i in range(M)],
        "R_32_100": _parse_int(src, r"def R_32_100 : ℕ := (\d+)"),
        "C_100": _parse_int(src, r"def M_100 \(i j : Fin 32\) : ℕ :=\s*10 \* K_10 \(p_idx i j\) \+ (\d+) - 100 \* B_int i j"),
        "b_radii": [int(x) for x in re.findall(r"let R\d : ℤ := min \(D : ℤ\) \(\((\d+) \* D / 32 \+ 5 : ℕ\) : ℤ\)", src)],
        "b_thresholds": _parse_B(src),
        "p_idx_fold": re.search(r"def p_idx \(i j : Fin 32\) : Fin 32 :=\s*⟨min \(i.1 \+ j.1\) \((\d+) - \(i.1 \+ j.1\)\)", src).group(1) == "62",
        "n_threshold_exp": _parse_int(src, r"(?s)theorem erdos_153_universal_ge_25_explicit.*?\(hn : 10 \^ (\d+) ≤ A\.card\)", ),
        "final_C_num": _parse_int(src, r"have hgap_main :\s*\((\d+) / 100 : ℝ\) -"),
        "final_R_div": _parse_int(src, r"(?s)have hgap_main :.*?\(\(R_32_100 : ℝ\) / (\d+)\) \* \(600 /", ),
        "final_K0": _parse_int(src, r"have hK0_val : .*?= (\d+)\.8 := by"),
        "final_lin": re.search(r"\(2 \* \(\(\(n : ℝ\) \+ 2\) \* 436\.8 \+ (6) \* \(n : ℝ\) \+ (50)\)\)", src) is not None,
        "final_target_num": _parse_int(src, r"have h2502 : \((\d+) / 100 : ℝ\) ≤ \(2 / \(n : ℝ\) \^ 2\) \* gapSqSum S"),
        "split_13000": _parse_int(src, r"(?:lemma|theorem) cert_R_eq : 80 \* \(∑ p : Fin 32, H_num p\) = R_32_100 \+ (\d+)"),
    }
    return cert


# ---------------------------------------------------------------------------
# 2. Exact certificate verification (row-wise Schur test + AM-GM test vectors)
# ---------------------------------------------------------------------------
def e4(d: int) -> int:
    return (4 - d) * (5 - d) if d < 4 else 0


def build_certificate(H, J, W, C_100, radii, thresholds):
    """Return (K, B, Mpq) exactly as the Lean definitions K_10, B_int, p_idx, M_100."""
    K = [2 * J[p] * H[p] - 10 * J[p] * J[p] for p in range(M)]
    B = [[sum(w if abs(i - j) <= t else 0 for t, w in thresholds) for j in range(M)] for i in range(M)]
    Pq = [[min(i + j, 2 * M - 2 - (i + j)) for j in range(M)] for i in range(M)]
    Mpq = [[10 * K[Pq[i][j]] + C_100 - 100 * B[i][j] for j in range(M)] for i in range(M)]
    return K, B, Pq, Mpq


def verify_certificate_exact(H, J, W, R, C_100, radii, thresholds, d_max=3000):
    """Exact verification of every integer inequality the Lean kernel checks by `decide`
    (cert_H_ge_45, cert_H_antitone, cert_K_antitone, cert_K_ge_200, cert_j_opt, cert_W_pos,
    cert_B_le_12, cert_R_eq, cert_schur_rows) and of `pointwise_gap_quad` for d <= d_max."""
    errs = []
    if not (len(H) == len(J) == len(W) == M and len(radii) == 3 and len(thresholds) == 3):
        return False, ["shape"], {}
    if any(h < 45 for h in H):
        errs.append("H_num < 45 somewhere")
    if any(H[p] < H[p + 1] for p in range(M - 1)):
        errs.append("H_num not antitone")
    if any(abs(2 * H[p] - 20 * J[p]) > 10 for p in range(M)):
        errs.append("j_int not the nearest integer to H/10")
    if any(w <= 0 for w in W) or any(W[i] != W[M - 1 - i] for i in range(M)):
        errs.append("W_int not positive/symmetric")
    K, B, Pq, Mpq = build_certificate(H, J, W, C_100, radii, thresholds)
    if any(k < 200 for k in K):
        errs.append("K_10 < 200")
    if any(K[p] < K[p + 1] for p in range(M - 1)):
        errs.append("K_10 not antitone")
    if any(b > 12 for row in B for b in row):
        errs.append("B_int > 12")
    if any(Mpq[i][j] != Mpq[j][i] for i in range(M) for j in range(M)):
        errs.append("M_100 not symmetric")
    # pointwise_gap_quad: d^2 >= 2 (H/10) d - K/10 + e4(d) for all p, 1 <= d <= d_max (exact)
    for p in range(M):
        Hp, Kp = Fraction(H[p], 10), Fraction(K[p], 10)
        for d in range(1, d_max + 1):
            if Fraction(d * d) < 2 * Hp * d - Kp + e4(d):
                errs.append(f"pointwise_gap_quad fails at p={p}, d={d}")
                break
    # cert_R_eq : 80 ΣH_num = R_32_100 + 13000  (exact integers, exactly the Lean statement)
    if 80 * sum(H) != R + 13000:
        errs.append("cert_R_eq fails (R_32_100 mismatch)")
    min_slack = None
    for i in range(M):
        lhs = sum(Mpq[i][j] * W[j] for j in range(M))
        slack = R * W[i] - lhs
        min_slack = slack if min_slack is None else min(min_slack, slack)
        if slack < 0:
            errs.append(f"Schur row {i} fails")
    # AM-GM consequence on exact rational test vectors:  c^T M c <= R c.c
    test_vecs = [[1 if k == i else 0 for k in range(M)] for i in range(M)]
    test_vecs.append([Fraction(w) for w in W])          # c = W
    test_vecs.append([Fraction(1)] * M)                 # uniform
    test_vecs.append([Fraction(1) / (k + 1) for k in range(M)])
    test_vecs.append([Fraction((-1) ** k * (k + 1)) for k in range(M)])
    worst = Fraction(0)
    for c in test_vecs:
        num = sum(Fraction(Mpq[i][j]) * c[i] * c[j] for i in range(M) for j in range(M))
        den = sum(ci * ci for ci in c)
        worst = max(worst, num / den)
    if worst > R:
        errs.append("AM-GM consequence violated on a test vector")
    info = {
        "K_10": K[:4] + ["..."], "sum_H_num": sum(H), "R_32_100": R, "R_over_3200_exact": str(Fraction(R, 3200)),
        "min_row_slack": str(min_slack), "max_test_quotient_over_R": float(worst / R),
        "C": str(Fraction(C_100, 100)), "R_over_3200": str(Fraction(R, 3200)),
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
# 3. Exact replay of the final numeric chain (Q_ge_25_of_small_diam, n >= 10^32)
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


def final_chain_exact(n: int, R: int, C_num=2504, K0_num=4368, target_num=2502, fourth_root: int | None = None):
    """Replay:  (n+1)/n * Q >= C - (R/3200)*(600/n^{1/4}) - 2((n+2)K0 + 6n + 50)/n^2  >= target
    and  target * n/(n+1) >= 25.   All exact (integer fourth root); returns dict of the pieces."""
    C = Fraction(C_num, 100)
    K0 = Fraction(K0_num, 10)
    r4 = fourth_root if fourth_root is not None else iroot4(n)
    herr1 = Fraction(R, 3200) * Fraction(600, r4)
    # herr2 = 2((n+2)K0 + 6n + 50)/n^2 with K0 = K0_num/10, scaled by 10 to stay integral
    herr2 = Fraction(2 * (n + 2) * K0_num + 120 * n + 1000, 10 * n * n)
    bound = C - herr1 - herr2
    T = Fraction(target_num, 100)
    final = T * Fraction(n, n + 1)
    return {
        "n": n, "n_fourth_root_used": r4, "herr1": str(herr1), "herr2": str(herr2),
        "herr1_le_1pct": herr1 <= Fraction(1, 100), "herr2_le_1pct": herr2 <= Fraction(1, 100),
        "bound_ge_target": bound >= T, "final_ge_25": final >= 25,
        "Q_lower_bound_exact": str(final), "Q_lower_bound_float": float(final),
        "ok": herr1 <= Fraction(1, 100) and herr2 <= Fraction(1, 100) and bound >= T and final >= 25,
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

    # schur_amgm_32 on the ACTUAL bin vector of this set: Σ M_ij c_i c_j <= R Σ c_i^2
    H, J, W, R, C100, radii, thr = cert_tables
    _, _, _, Mpq = build_certificate(H, J, W, C100, radii, thr)
    bins = [min(31, 32 * a // D) if D > 0 else 0 for a in A0]
    cnt = [0] * M
    for b in bins:
        cnt[b] += 1
    c = [Fraction(x, n) for x in cnt]
    num = sum(Mpq[i][j] * c[i] * c[j] for i in range(M) for j in range(M))
    den = sum(ci * ci for ci in c)
    assert num <= R * den, f"{name}: schur_amgm_32 violated on actual bins"
    out["schur_quotient_float"] = round(float(num / den), 3) if den else None
    return out


# ---------------------------------------------------------------------------
# 5. Driver
# ---------------------------------------------------------------------------
def run_self_test() -> tuple[bool, dict]:
    cert = lean_certificate()
    H, J, W, R, C100, radii, thr = (cert["H_num"], cert["j_int"], cert["W_int"], cert["R_32_100"],
                                   cert["C_100"], cert["b_radii"], cert["b_thresholds"])
    tables = (H, J, W, R, C100, radii, thr)
    ok_cert, errs, _ = verify_certificate_exact(H, J, W, R, C100, radii, thr)
    min14 = [0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129]
    try:
        res14 = check_concrete("exact_minimizer_n14", min14, tables)
        pos_sets = res14["Q_exact"] == "338/35"
    except AssertionError as exc:
        pos_sets = False
    # Negative controls: each MUST be rejected
    badJ = list(J); badJ[0] -= 2
    neg1 = not verify_certificate_exact(H, badJ, W, R, C100, radii, thr)[0]
    badW = list(W); badW[0] = badW[31] = 0
    neg2 = not verify_certificate_exact(H, J, badW, R, C100, radii, thr)[0]
    neg3 = not verify_certificate_exact(H, J, W, R + 1, C100, radii, thr)[0]      # R too large by 1 breaks cert_R_eq
    neg3b = not verify_certificate_exact(H, J, W, R - 600, C100, radii, thr)[0]  # infeasible R fails the rows
    neg4 = not verify_certificate_exact(H, J, W, R, 2600, radii, thr)[0]         # infeasible C = 26.00
    neg5 = not is_sidon([0, 1, 2, 3])
    neg6 = not final_chain_exact(10 ** 16, R)["ok"]       # threshold far too small: chain MUST fail
    neg7 = not final_chain_exact(10 ** 32, R, fourth_root=10 ** 6)["ok"]  # wrong 4th root (10^6 < 10^8) -> chain fails
    pos_chain = final_chain_exact(10 ** 32, R)
    pos = ok_cert and pos_sets and pos_chain["ok"]
    neg = neg1 and neg2 and neg3 and neg3b and neg4 and neg5 and neg6 and neg7
    return pos and neg, {
        "positive_controls": {"certificate_exact": ok_cert, "minimizer_n14_identities": pos_sets,
                              "final_chain_at_1e32": pos_chain["ok"], "certificate_errors": errs[:5]},
        "negative_controls": {"corrupted_j_int_rejected": neg1, "zero_weight_rejected": neg2,
                              "R_plus_1_rejected": neg3, "infeasible_R_rejected": neg3b,
                              "infeasible_C_26_rejected": neg4, "non_sidon_rejected": neg5,
                              "threshold_1e16_rejected": neg6, "wrong_fourth_root_rejected": neg7},
        "positive_control_passed": pos, "negative_controls_passed": neg,
    }


def run_verify() -> tuple[bool, dict]:
    cert = lean_certificate()
    H, J, W, R, C100, radii, thr = (cert["H_num"], cert["j_int"], cert["W_int"], cert["R_32_100"],
                                   cert["C_100"], cert["b_radii"], cert["b_thresholds"])
    tables = (H, J, W, R, C100, radii, thr)
    checks = {}
    checks["parsed_from_lean"] = {"H_num_head": H[:6], "j_int_head": J[:6], "W_int_head": W[:4],
                                  "R_32_100": R, "C_100": C100, "b_radii": radii, "b_thresholds": thr,
                                  "p_idx_fold_62": cert["p_idx_fold"], "n_threshold_exp": cert["n_threshold_exp"],
                                  "final_C_num": cert["final_C_num"], "final_R_div": cert["final_R_div"],
                                  "final_K0": cert["final_K0"], "final_linear_terms_present": cert["final_lin"],
                                  "final_target_num": cert["final_target_num"], "split_13000": cert["split_13000"]}
    # consistency of the parsed constants with the hard-coded structure of the Lean proof
    assert cert["final_C_num"] == C100 and cert["final_R_div"] == 3200 and cert["p_idx_fold"], "parsed constants inconsistent"
    assert cert["n_threshold_exp"] == 32 and cert["final_lin"] and cert["final_target_num"] == 2502, "parsed final chain inconsistent"
    ok_cert, errs, cert_info = verify_certificate_exact(H, J, W, R, C100, radii, thr)
    assert ok_cert, errs
    K = [2 * J[p] * H[p] - 10 * J[p] * J[p] for p in range(M)]
    # the Lean literal is 436.8 = K_10(0)/10 ; we parsed its integer part, so compare 10*(K0/10)
    assert cert["final_K0"] * 10 + 8 == K[0], f"hK0_val constant 436.8 != K_10(0)/10 = {K[0]/10} from the table"
    assert cert["split_13000"] == 13000, "cert_R_eq split constant"
    checks["certificate_exact"] = cert_info
    spec = spectral_cross_check(H, J, W, C100, radii, thr, R)
    assert spec["schur_consistent"], spec
    checks["spectral_cross_check_float"] = spec
    # hR_eq_r identity: 4/32 * ΣH/10 - 130/(32*2) == (1/2)(R/3200)  (D > 0 cancels)
    lhs = Fraction(4, 32) * Fraction(sum(H), 10) - Fraction(130, 64)
    assert lhs == Fraction(1, 2) * Fraction(R, 3200), "hR_eq_r identity"
    checks["hR_eq_r_identity_exact"] = True
    # final chain at the exact threshold, with the exact fourth root 10^8 used in Lean
    n = 10 ** 32
    chain = final_chain_exact(n, R, K0_num=K[0], fourth_root=10 ** 8)
    assert chain["ok"], chain
    # (n+1)/n * Q = (2/n^2) gapSqSum given 2t = n(n+1)  (exact, symbolic check at this n)
    t = Fraction(n * (n + 1), 2)
    assert Fraction(2 * t, n * n) == Fraction(n + 1, n), "gapSqSum/Q conversion"
    # minimal n for which the chain with fourth root floor(n^1/4) holds (informational, exact search on decades)
    checks["final_chain_at_1e32"] = chain
    # concrete Sidon sets
    sets = [("exact_minimizer_n14", [0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129])]
    sets += [(f"erdos_turan_p{p}", erdos_turan(p)) for p in (17, 37, 73, 257, 1009)]
    sets += [(f"ruzsa_p{p}", ruzsa_set(p, g)) for p, g in ((17, 3), (37, 2), (73, 5), (257, 3), (1013, 3))]
    checks["concrete_sidon_sets"] = [check_concrete(nm, A, tables) for nm, A in sets]
    # Q >= 25 cannot hold for small n (f(14) ~ 9.66): the explicit threshold is essential, record it
    checks["note_small_n"] = "Q(A_14) = 338/35 < 25: the bound is asymptotic (n >= 10^32), as stated."
    return True, {**checks, "independent_recomputation": True,
                  "independent_method": "power-iteration lambda_max(M) <= R (float) + exact AM-GM test vectors + exact final-chain replay"}


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent checker for Erdős #153 universal lower bound (Lean 4)")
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
