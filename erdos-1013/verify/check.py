#!/usr/bin/env python3
"""
Independent from-scratch verifier for Erdős Problem #1013 partial result bundle.

Independently checks (without reusing any C++ search code):
1. Sharp Ramsey bootstrap lower-bound table h3(7)..h3(12) >= (43, 54, 66, 80, 95, 111)
   from h3(6) >= 33 and published R(3, t) upper bounds (two independent methods:
   monotone fixed-point closure vs explicit witness chain), plus negative controls.
2. Shearer's 1983 function f(x), exact ODE (1+x)f(x) + (x^2-x)f'(x) = 1, convexity
   tangent inequality, and closed-form log lower bound (two independent methods:
   symbolic sympy vs numerical composite Simpson quadrature), plus negative controls.
3. Exact triangle-free chromatic witnesses: C_5 (n=5, chi=3), Grötzsch M(C_5) (n=11, chi=4),
   and our freshly discovered G22 (n=22, chi=5) and G25 (n=25, chi=5, Delta=7),
   verified via from-scratch graph6 decoder + independent networkx cross-check +
   two independent SAT solvers (Cadical195 and Glucose42) + edge-by-edge coloring
   verification + positive/negative mutation controls.

Writes verify/report.json with --verify.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import math
import pathlib
import sys
from typing import Dict, List, Optional, Sequence, Tuple

import networkx as nx
import sympy as sp
from pysat.solvers import Cadical195, Glucose42

# ---------------------------------------------------------------------------
# Published Ramsey R(3, t) upper bounds (Goedgebeur-Radziszowski 2013,
# arXiv:1210.5826v4; Lesser for R(3, 12) <= 59)
# ---------------------------------------------------------------------------
RAMSEY_R3_UPPER: Dict[int, int] = {
    3: 6,
    4: 9,
    5: 14,
    6: 18,
    7: 23,
    8: 28,
    9: 36,
    10: 42,
    11: 50,
    12: 59,
    13: 68,
    14: 77,
    15: 87,
    16: 98,
}

# Exoo-Goedgebeur (2019, arXiv:1805.06713v4) Table 1 / Kostochka recurrence baseline
EXOO_GOEDGEBEUR_2019_LB: Dict[int, int] = {
    6: 32,
    7: 41,
    8: 51,
    9: 63,
    10: 76,
    11: 91,
    12: 107,
}

CLAIMED_RAMSEY_TABLE: Dict[int, int] = {
    7: 43,
    8: 54,
    9: 66,
    10: 80,
    11: 95,
    12: 111,
}

# Freshly discovered triangle-free 5-chromatic witnesses
G22_GRAPH6 = r"U?CHGAQ|@RG@XGAty@HHHQ?FJ?RP???sMtCHcpa_"
G25_GRAPH6 = "XFw@???pjAB?@JBiWw?_ECobFcBBG_v??Ggw`BAS?CFCAf@GSOE"


# ---------------------------------------------------------------------------
# 1. Ramsey bootstrap table verification (two independent methods)
# ---------------------------------------------------------------------------
def ramsey_fixed_point(h6_lb: int, r3_upper: Dict[int, int], max_k: int = 12) -> Dict[int, int]:
    """Method A: monotone fixed-point closure of h3(k+1) >= h3(k) + t whenever h3(k+1) >= R(3,t)."""
    lb: Dict[int, int] = {6: h6_lb}
    for k in range(7, max_k + 1):
        lb[k] = lb[k - 1]
    changed = True
    while changed:
        changed = False
        for k in range(6, max_k):
            if lb[k + 1] < lb[k]:
                lb[k + 1] = lb[k]
                changed = True
            for t, R in r3_upper.items():
                if lb[k + 1] >= R and lb[k] + t > lb[k + 1]:
                    lb[k + 1] = lb[k] + t
                    changed = True
    return lb


def ramsey_explicit_chain_check(
    h6_lb: int,
    r3_upper: Dict[int, int],
    target: Dict[int, int],
) -> Tuple[bool, List[str]]:
    """Method B: explicit step-by-step witness chain mirroring Lean's h3_ramsey_table."""
    steps = [
        (6, 7, 8, 28),
        (6, 7, 9, 36),
        (6, 7, 10, 42),
        (7, 8, 10, 42),
        (7, 8, 11, 50),
        (8, 9, 11, 50),
        (8, 9, 12, 59),
        (9, 10, 12, 59),
        (9, 10, 14, 77),
        (10, 11, 14, 77),
        (10, 11, 15, 87),
        (11, 12, 15, 87),
        (11, 12, 16, 98),
    ]
    lb: Dict[int, int] = {6: h6_lb}
    for k in range(7, 13):
        lb[k] = lb[k - 1]
    log: List[str] = []
    for k, kp1, t, R in steps:
        assert kp1 == k + 1
        if r3_upper.get(t) != R:
            return False, [f"R(3,{t}) mismatch: expected {R}, got {r3_upper.get(t)}"]
        if lb[kp1] < lb[k]:
            lb[kp1] = lb[k]
        if lb[kp1] < R:
            return False, [f"bootstrap failed at k={k}->k'={kp1}: lb[{kp1}]={lb[kp1]} < R(3,{t})={R}"]
        new_val = lb[k] + t
        if new_val > lb[kp1]:
            lb[kp1] = new_val
            log.append(f"h3({kp1}) >= h3({k}) + {t} >= {lb[k]} + {t} = {lb[kp1]} (via R(3,{t}) <= {R})")
    for k, req in target.items():
        if lb.get(k, 0) < req:
            return False, [f"target h3({k}) >= {req} not reached (got {lb.get(k, 0)})"]
    return True, log


# ---------------------------------------------------------------------------
# 2. Shearer's function & ODE verification (symbolic + numerical quadrature)
# ---------------------------------------------------------------------------
def shearer_f_simpson(x: float, n_sub: int = 20000) -> float:
    """Method A (numerical): composite Simpson's rule on ∫_0^1 (1-t)/(1+(x-1)t) dt."""
    if x <= 0.0:
        return 1.0
    h = 1.0 / n_sub

    def integrand(t: float) -> float:
        return (1.0 - t) / (1.0 + (x - 1.0) * t)

    total = integrand(0.0) + integrand(1.0)
    for i in range(1, n_sub):
        w = 4.0 if (i % 2 == 1) else 2.0
        total += w * integrand(i * h)
    return total * (h / 3.0)


def shearer_g_simpson(x: float, n_sub: int = 20000) -> float:
    """Composite Simpson's rule on ∫_0^1 -((1-t)*t)/(1+(x-1)t)^2 dt."""
    h = 1.0 / n_sub

    def integrand(t: float) -> float:
        d = 1.0 + (x - 1.0) * t
        return -((1.0 - t) * t) / (d * d)

    total = integrand(0.0) + integrand(1.0)
    for i in range(1, n_sub):
        w = 4.0 if (i % 2 == 1) else 2.0
        total += w * integrand(i * h)
    return total * (h / 3.0)


def shearer_f_closed(x: float) -> float:
    if x <= 0.0:
        return 1.0
    if abs(x - 1.0) < 1e-12:
        return 0.5
    return (x * math.log(x) - x + 1.0) / ((x - 1.0) ** 2)


def verify_shearer_analysis() -> Dict[str, object]:
    """Symbolic (sympy) + numerical (Simpson) verification of Shearer's identities."""
    x = sp.Symbol("x", positive=True)
    f_expr = (x * sp.log(x) - x + 1) / (x - 1) ** 2
    g_expr = sp.diff(f_expr, x)
    ode_residual = sp.simplify((1 + x) * f_expr + (x ** 2 - x) * g_expr - 1)
    ode_symbolic_zero = (ode_residual == 0)

    # Check integral matches closed form + ODE + tangent inequality on a grid
    grid = [0.1, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0, 10.0, 25.0, 50.0]
    max_closed_err = 0.0
    max_ode_err = 0.0
    min_tangent_gap = float("inf")
    log_bound_ok = True

    f_vals = {v: shearer_f_simpson(v) for v in grid}
    g_vals = {v: shearer_g_simpson(v) for v in grid}

    for v in grid:
        max_closed_err = max(max_closed_err, abs(f_vals[v] - shearer_f_closed(v)))
        max_ode_err = max(max_ode_err, abs((1.0 + v) * f_vals[v] + (v * v - v) * g_vals[v] - 1.0))
        if v >= 3.0:
            if f_vals[v] < (math.log(v) - 1.0) / v - 1e-12:
                log_bound_ok = False
        # Tangent at y = 0
        gap0 = 1.0 - (f_vals[v] + (0.0 - v) * g_vals[v])
        min_tangent_gap = min(min_tangent_gap, gap0)
        for y in grid:
            gap = f_vals[y] - (f_vals[v] + (y - v) * g_vals[v])
            min_tangent_gap = min(min_tangent_gap, gap)

    # Negative control: wrong sign on g(x) violates ODE
    neg_wrong_sign_ode_err = abs((1.0 + 2.0) * f_vals[2.0] - (4.0 - 2.0) * g_vals[2.0] - 1.0)
    neg_ode_detected = neg_wrong_sign_ode_err > 0.1

    return {
        "ode_symbolic_zero": ode_symbolic_zero,
        "max_closed_form_err": max_closed_err,
        "max_ode_numerical_err": max_ode_err,
        "min_tangent_gap": min_tangent_gap,
        "log_bound_ok": log_bound_ok,
        "neg_ode_detected": neg_ode_detected,
        "ok": (
            ode_symbolic_zero
            and max_closed_err < 1e-10
            and max_ode_err < 1e-10
            and min_tangent_gap >= -1e-12
            and log_bound_ok
            and neg_ode_detected
        ),
    }


# ---------------------------------------------------------------------------
# 3. Independent graph6 decoder, triangle check, and dual-SAT coloring oracle
# ---------------------------------------------------------------------------
def decode_graph6_scratch(s: str) -> Tuple[int, List[Tuple[int, int]]]:
    """From-scratch graph6 decoder (n <= 62), completely independent of networkx."""
    data = s.encode("ascii")
    if len(data) < 1:
        raise ValueError("empty graph6 string")
    n = data[0] - 63
    if not (0 <= n <= 62):
        raise ValueError(f"unsupported n={n} in scratch decoder")
    bits: List[int] = []
    for byte in data[1:]:
        val = byte - 63
        if not (0 <= val < 64):
            raise ValueError(f"invalid graph6 byte {byte}")
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((val >> shift) & 1)
    needed = n * (n - 1) // 2
    if len(bits) < needed:
        raise ValueError("truncated graph6 bitstring")
    edges: List[Tuple[int, int]] = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, edges


def build_cycle5() -> Tuple[int, List[Tuple[int, int]]]:
    return 5, [(i, (i + 1) % 5) if i < (i + 1) % 5 else ((i + 1) % 5, i) for i in range(5)]


def build_mycielski(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    new_edges: List[Tuple[int, int]] = []
    for u, v in edges:
        a, b = (u, v) if u < v else (v, u)
        new_edges.append((a, b))
        new_edges.append((a, n + b))
        new_edges.append((b, n + a))
    apex = 2 * n
    for i in range(n):
        new_edges.append((n + i, apex))
    new_edges.sort()
    return 2 * n + 1, new_edges


def count_triangles(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u == v:
            raise ValueError(f"self-loop on vertex {u}")
        adj[u].add(v)
        adj[v].add(u)
    tris = 0
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[v]:
                    if w > v and w in adj[u]:
                        tris += 1
    return tris


def verify_coloring(n: int, edges: Sequence[Tuple[int, int]], k: int, colors: Sequence[int]) -> bool:
    if len(colors) != n:
        return False
    if any(not (0 <= c < k) for c in colors):
        return False
    for u, v in edges:
        if colors[u] == colors[v]:
            return False
    return True


def sat_k_coloring(
    n: int,
    edges: Sequence[Tuple[int, int]],
    k: int,
    solver_cls,
) -> Optional[List[int]]:
    """Returns a valid k-coloring if k-colorable, else None (UNSAT)."""
    if k == 0:
        return [] if n == 0 else None
    cnf: List[List[int]] = []

    def var(v: int, c: int) -> int:
        return v * k + c + 1

    for v in range(n):
        cnf.append([var(v, c) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                cnf.append([-var(v, c1), -var(v, c2)])
    for u, v in edges:
        for c in range(k):
            cnf.append([-var(u, c), -var(v, c)])

    with solver_cls(bootstrap_with=cnf) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
        colors: List[int] = []
        for v in range(n):
            assigned = [c for c in range(k) if var(v, c) in model]
            if len(assigned) != 1:
                raise RuntimeError("SAT model did not assign unique color")
            colors.append(assigned[0])
        return colors


def exact_indep_num(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    """Compute exact independence number alpha(G) via maximum clique on complement (networkx)."""
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    Gc = nx.complement(G)
    return max((len(c) for c in nx.find_cliques(Gc)), default=0)


def check_tf_k_chromatic_witness(
    name: str,
    n: int,
    edges: Sequence[Tuple[int, int]],
    expected_chi: int,
    graph6: Optional[str] = None,
) -> Dict[str, object]:
    """Full independent verification of a triangle-free k-chromatic graph."""
    # Cross-check graph6 decoding against networkx if provided
    nx_match = True
    if graph6 is not None:
        G_nx = nx.from_graph6_bytes(graph6.encode("ascii"))
        nx_edges = sorted((min(u, v), max(u, v)) for u, v in G_nx.edges())
        scratch_edges = sorted((min(u, v), max(u, v)) for u, v in edges)
        nx_match = (G_nx.number_of_nodes() == n and nx_edges == scratch_edges)

    tris = count_triangles(n, edges)
    degs = [0] * n
    for u, v in edges:
        degs[u] += 1
        degs[v] += 1
    avg_deg = (2.0 * len(edges) / n) if n > 0 else 0.0

    # Two independent SAT solvers for (expected_chi - 1)-uncolorability
    col_prev_cad = sat_k_coloring(n, edges, expected_chi - 1, Cadical195)
    col_prev_glu = sat_k_coloring(n, edges, expected_chi - 1, Glucose42)
    # Explicit coloring for expected_chi
    col_k = sat_k_coloring(n, edges, expected_chi, Cadical195)
    col_k_valid = col_k is not None and verify_coloring(n, edges, expected_chi, col_k)

    # Shearer independence number sanity check
    alpha = exact_indep_num(n, edges)
    shearer_lb = n * shearer_f_closed(avg_deg)
    shearer_ok = (alpha + 1e-9 >= shearer_lb)

    ok = (
        nx_match
        and tris == 0
        and col_prev_cad is None
        and col_prev_glu is None
        and col_k_valid
        and shearer_ok
    )
    return {
        "name": name,
        "n": n,
        "m": len(edges),
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "avg_deg": round(avg_deg, 6),
        "triangles": tris,
        "expected_chi": expected_chi,
        "prev_colorable_cadical": col_prev_cad is not None,
        "prev_colorable_glucose": col_prev_glu is not None,
        "k_coloring_verified": col_k_valid,
        "alpha": alpha,
        "shearer_lb": round(shearer_lb, 6),
        "shearer_ok": shearer_ok,
        "nx_decoder_match": nx_match,
        "ok": ok,
    }


# ---------------------------------------------------------------------------
# Self-test (positive + negative controls) & Full verify
# ---------------------------------------------------------------------------
def run_self_test() -> Tuple[bool, Dict[str, object]]:
    # Positive controls
    c5_n, c5_e = build_cycle5()
    grot_n, grot_e = build_mycielski(c5_n, c5_e)
    pos_c5 = check_tf_k_chromatic_witness("C5_positive", c5_n, c5_e, 3)
    pos_grot = check_tf_k_chromatic_witness("Grotzsch_positive", grot_n, grot_e, 4)

    # Negative control 1: add a triangle edge to G22 -> must be rejected (triangles > 0)
    g22_n, g22_e = decode_graph6_scratch(G22_GRAPH6)
    adj0 = [v for u, v in g22_e if u == 0] + [u for u, v in g22_e if v == 0]
    tri_edge = (min(adj0[0], adj0[1]), max(adj0[0], adj0[1]))
    g22_with_tri = sorted(set(g22_e) | {tri_edge})
    neg_triangle = check_tf_k_chromatic_witness("G22_mutated_triangle", g22_n, g22_with_tri, 5)
    neg_triangle_rejected = (not neg_triangle["ok"]) and (neg_triangle["triangles"] > 0)

    # Negative control 2: delete vertex 0 from G22 -> becomes 4-colorable (h3(5) = 22 is tight!)
    g22_minus_v0 = [(u - 1, v - 1) for u, v in g22_e if u != 0 and v != 0]
    neg_deleted_v = check_tf_k_chromatic_witness("G22_mutated_del_v0", g22_n - 1, g22_minus_v0, 5)
    neg_deleted_rejected = (
        not neg_deleted_v["ok"]
        and neg_deleted_v["prev_colorable_cadical"]
        and neg_deleted_v["prev_colorable_glucose"]
    )

    # Negative control 3: corrupt valid 5-coloring of G22 by forcing edge endpoints same color
    valid_col = sat_k_coloring(g22_n, g22_e, 5, Cadical195)
    assert valid_col is not None
    bad_col = list(valid_col)
    u0, v0 = g22_e[0]
    bad_col[v0] = bad_col[u0]
    neg_bad_coloring_rejected = not verify_coloring(g22_n, g22_e, 5, bad_col)

    # Negative control 4: downgrade h3(6) from 33 to 32 -> Ramsey bootstrap MUST NOT reach h3(7) >= 43
    lb_32 = ramsey_fixed_point(32, RAMSEY_R3_UPPER, 12)
    neg_h6_32_rejected = (lb_32[7] < 43)

    # Negative control 5: bogus inflated target h3(7) >= 44 -> explicit chain check rejects
    ok_bogus, _ = ramsey_explicit_chain_check(33, RAMSEY_R3_UPPER, {7: 44})
    neg_inflated_rejected = not ok_bogus

    pos_ok = bool(pos_c5["ok"] and pos_grot["ok"])
    neg_ok = bool(
        neg_triangle_rejected
        and neg_deleted_rejected
        and neg_bad_coloring_rejected
        and neg_h6_32_rejected
        and neg_inflated_rejected
    )
    details = {
        "positive_controls": {"C5": pos_c5["ok"], "Grotzsch": pos_grot["ok"]},
        "negative_controls": {
            "G22_added_triangle_rejected": neg_triangle_rejected,
            "G22_deleted_vertex_4colorable_rejected": neg_deleted_rejected,
            "G22_corrupted_coloring_rejected": neg_bad_coloring_rejected,
            "ramsey_h6_32_cannot_reach_43": neg_h6_32_rejected,
            "ramsey_inflated_44_rejected": neg_inflated_rejected,
            "ramsey_lb_from_h6_32_k7": lb_32[7],
        },
        "positive_control_passed": pos_ok,
        "negative_controls_passed": neg_ok,
    }
    return (pos_ok and neg_ok), details


def run_verify(pdir: pathlib.Path) -> int:
    st_ok, st_details = run_self_test()

    # 1. Ramsey table (two independent methods)
    fp_table = ramsey_fixed_point(33, RAMSEY_R3_UPPER, 12)
    chain_ok, chain_log = ramsey_explicit_chain_check(33, RAMSEY_R3_UPPER, CLAIMED_RAMSEY_TABLE)
    fp_matches_claim = all(fp_table[k] == CLAIMED_RAMSEY_TABLE[k] for k in CLAIMED_RAMSEY_TABLE)
    strictly_beats_eg2019 = all(
        CLAIMED_RAMSEY_TABLE[k] > EXOO_GOEDGEBEUR_2019_LB[k] for k in CLAIMED_RAMSEY_TABLE
    )
    ramsey_ok = fp_matches_claim and chain_ok and strictly_beats_eg2019

    # 2. Shearer symbolic + numerical verification
    shearer_res = verify_shearer_analysis()

    # 3. Witnesses
    c5_n, c5_e = build_cycle5()
    grot_n, grot_e = build_mycielski(c5_n, c5_e)
    g22_n, g22_e = decode_graph6_scratch(G22_GRAPH6)
    g25_n, g25_e = decode_graph6_scratch(G25_GRAPH6)

    witness_results = [
        check_tf_k_chromatic_witness("C5", c5_n, c5_e, 3),
        check_tf_k_chromatic_witness("Grotzsch_M_C5", grot_n, grot_e, 4),
        check_tf_k_chromatic_witness("G22_discovered", g22_n, g22_e, 5, graph6=G22_GRAPH6),
        check_tf_k_chromatic_witness("G25_Delta7_discovered", g25_n, g25_e, 5, graph6=G25_GRAPH6),
    ]
    witnesses_ok = all(w["ok"] for w in witness_results)

    independent_recomputation = bool(
        ramsey_ok and shearer_res["ok"] and witnesses_ok
    )
    all_ok = bool(
        st_ok
        and st_details["positive_control_passed"]
        and st_details["negative_controls_passed"]
        and independent_recomputation
    )

    report = {
        "checked_at": dt.datetime.now(dt.timezone.utc).isoformat(),
        "problem": 1013,
        "verdict": "accepted" if all_ok else "rejected",
        "positive_control_passed": bool(st_details["positive_control_passed"]),
        "negative_controls_passed": bool(st_details["negative_controls_passed"]),
        "independent_recomputation": independent_recomputation,
        "self_test": st_details,
        "ramsey_table": {
            "h6_input": 33,
            "fixed_point_method_A": {str(k): fp_table[k] for k in range(6, 13)},
            "claimed_table": {str(k): v for k, v in CLAIMED_RAMSEY_TABLE.items()},
            "exoo_goedgebeur_2019_baseline": {str(k): v for k, v in EXOO_GOEDGEBEUR_2019_LB.items()},
            "gains_over_eg2019": {
                str(k): CLAIMED_RAMSEY_TABLE[k] - EXOO_GOEDGEBEUR_2019_LB[k]
                for k in CLAIMED_RAMSEY_TABLE
            },
            "explicit_chain_method_B_ok": chain_ok,
            "explicit_chain_log": chain_log,
            "ok": ramsey_ok,
        },
        "shearer_analysis": shearer_res,
        "witnesses": witness_results,
    }

    out_path = pdir / "verify" / "report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if all_ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent verifier for Erdős #1013")
    ap.add_argument("--self-test", action="store_true", help="Run positive & negative control checks")
    ap.add_argument("--verify", action="store_true", help="Run full verification and write verify/report.json")
    args = ap.parse_args()

    pdir = pathlib.Path(__file__).resolve().parent.parent
    if args.self_test and not args.verify:
        ok, details = run_self_test()
        print(json.dumps(details, indent=2, ensure_ascii=False))
        return 0 if ok else 1
    return run_verify(pdir)


if __name__ == "__main__":
    raise SystemExit(main())
