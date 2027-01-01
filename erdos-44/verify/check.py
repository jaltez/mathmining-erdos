#!/usr/bin/env python3
"""
Independent from-scratch checker for the Erdős Problem #44 partial result
(Lean 4 kernel proof `Erdos44Quantitative.erdos_44_one_div_sqrt_two` in
lean/Erdos44.lean: separated-block + Bose–Chowla extension, density 1/sqrt(2)).

Standard library only; exact integer / Fraction arithmetic; imports nothing from
experiments/.  The Lean 4 kernel is the primary mechanical oracle; this checker
independently reconstructs and audits the construction and the final numerical
inequality chain.

Stages
------
--self-test : positive controls (Bose–Chowla sets and separated-block extensions
              pass the Sidon test, range and cardinality checks; exact density
              inequality accepted for a real witness) and negative controls
              (mutated Bose–Chowla set, non-Sidon prefix, undeleted block,
              too-small shift, insufficient density budget are all rejected).
--verify    : (1) static audit of the Lean source (no `sorry`/`admit`/`native_decide`,
                  main theorem present, expected constants `4 * A.card ^ 2`,
                  `3 * N + 2`, `p ^ 2 - 2`, Bertrand invocation);
              (2) independent recomputation: build Bose–Chowla sets over
                  F_p[x]/(x^2-d) for primes p = 3,5,7,11,13,17,19,23,29,31,83,101,257,
                  verify |S| = p, S ⊆ [0,p²-2], Sidon; build the separated-block
                  completion for concrete Sidon prefixes and verify A∪B Sidon,
                  range and |B| >= |S| - 4|A|²;
              (3) exact replay of the final analytic inequality for a witness
                  satisfying the Lean proof's hypotheses (p > 8N²/ε), using
                  exact Fraction squaring (no floating point);
              (4) check the independent strong witness A = {1}, p = 83, ε = 1/10.
              Writes verify/report.json.

Usage: python3 check.py [--self-test] [--verify]
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN = HERE.parent / "lean" / "Erdos44.lean"


# ---------------------------------------------------------------------------
# Basic arithmetic / Sidon predicates
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_sidon(S) -> bool:
    """A finite set of integers is Sidon iff all unordered pair sums (with
    repetition allowed, i.e. including doubles) are distinct."""
    A = sorted(set(S))
    seen = set()
    for i in range(len(A)):
        ai = A[i]
        for j in range(i, len(A)):
            s = ai + A[j]
            if s in seen:
                return False
            seen.add(s)
    return True


def factor_distinct(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


# ---------------------------------------------------------------------------
# Bose–Chowla sets via F_{p²} = F_p[x]/(x² - d), d a quadratic non-residue
# ---------------------------------------------------------------------------
def _nonresidue(p: int) -> int:
    for d in range(2, p):
        if pow(d, (p - 1) // 2, p) == p - 1:
            return d
    raise ValueError(f"no quadratic non-residue mod {p}")


def _mul(a, b, d, p):
    return (
        (a[0] * b[0] + d * a[1] * b[1]) % p,
        (a[0] * b[1] + a[1] * b[0]) % p,
    )


def _pow(a, e, d, p):
    r = (1, 0)
    while e:
        if e & 1:
            r = _mul(r, a, d, p)
        a = _mul(a, a, d, p)
        e >>= 1
    return r


def bose_chowla(p: int) -> list[int]:
    """Return {a ∈ [0, p²-2] : θ^a - θ ∈ F_p} for a generator θ of F_{p²}*."""
    if not is_prime(p) or p < 3:
        raise ValueError("Bose–Chowla construction requires an odd prime")
    d = _nonresidue(p)
    N = p * p - 1
    pfs = factor_distinct(N)
    theta = None
    for t1 in range(1, p):
        for t0 in range(p):
            t = (t0, t1)
            if all(_pow(t, N // r, d, p) != (1, 0) for r in pfs):
                theta = t
                break
        if theta is not None:
            break
    if theta is None:
        raise RuntimeError(f"no generator found for p={p}")
    # θ^a - θ lies in F_p iff the x-coordinates match (θ^a)[1] == θ[1].
    x = (1, 0)
    B = []
    for a in range(N):
        if x[1] == theta[1]:
            B.append(a)
        x = _mul(x, theta, d, p)
    return B


def bc_valid(S, p: int) -> bool:
    return (
        len(S) == p
        and len(set(S)) == p
        and all(0 <= s < p * p - 1 for s in S)
        and is_sidon(S)
    )


def verify_bc(p: int) -> dict:
    S = bose_chowla(p)
    ok = bc_valid(S, p)
    if not ok:
        raise AssertionError(f"Bose–Chowla verification failed for p={p}")
    return {
        "p": p,
        "size": len(S),
        "max": max(S),
        "bound": p * p - 2,
        "sidon": True,
    }


# ---------------------------------------------------------------------------
# Separated-block extension (mirrors the Lean definitions)
# ---------------------------------------------------------------------------
def lean_extension(A, S, L=None):
    A = sorted(set(A))
    S = sorted(set(S))
    N = max(A)
    if L is None:
        L = max(S)
    t = L + 3 * N + 2
    M = 2 * L + 3 * N + 2  # = t + L
    B0 = [s + t for s in S]
    D = {abs(a - b) for i, a in enumerate(A) for b in A[i + 1:]}
    Sig = {a + b for a in A for b in A}
    B = [
        b for b in B0
        if all((b2 == b or abs(b - b2) not in D) and (b + b2) not in Sig for b2 in B0)
    ]
    return B, M, t, B0, D, Sig


def verify_extension(A, S, L=None) -> dict:
    A = sorted(set(A))
    N = max(A)
    if L is None:
        L = max(S)
    B, M, t, B0, D, Sig = lean_extension(A, S, L)
    checks = {
        "A_sidon": is_sidon(A),
        "S_sidon": is_sidon(S),
        "t_gt_2N": t > 2 * N,
        "t_gt_N_plus_L": t > N + L,
        "B_range": all(N + 1 <= b <= M for b in B),
        "B0_range": all(t <= b <= t + L for b in B0),
        "B_subset_B0": set(B) <= set(B0),
        "M_formula": M == t + L,
        "union_sidon": is_sidon(A + B),
        "card_bound": len(S) <= len(B) + 4 * len(A) ** 2,
        "B0_size": len(B0) == len(S),
        "S_le_L": max(S) <= L,
        "deleted_count": len(S) - len(B) == len(B0) - len(B),
        "deleted_budget": len(B0) - len(B) <= 4 * len(A) ** 2,
    }
    return {
        "ok": all(checks.values()),
        "checks": checks,
        "N": N,
        "L": L,
        "t": t,
        "M": M,
        "size_A": len(A),
        "size_S": len(S),
        "size_B": len(B),
        "size_union": len(A) + len(B) if set(A).isdisjoint(B) else len(set(A + B)),
        "deleted": len(B0) - len(B),
        "forbidden_diffs": len(D),
        "forbidden_sums": len(Sig),
        "B": B,
        "S": sorted(S),
    }


# ---------------------------------------------------------------------------
# Exact density inequality: (1/√2 - eps)√M ≤ K, in rational arithmetic
# ---------------------------------------------------------------------------
def density_ineq_exact(M: int, K: int, eps: Fraction) -> tuple[bool, str]:
    """Decide (1/√2 - ε)√M ≤ K exactly by rational squaring (for K ≥ 0, which
    covers every call in this checker; a negative K is rejected conservatively).

    With r = √2: (1/r - ε)√M ≤ K
      iff (1 - ε r)√M ≤ K r.
    If ε r ≥ 1 the LHS ≤ 0 and the inequality holds.  Otherwise both sides are
    nonnegative and squaring gives
      (1 - 2εr + 2ε²) M ≤ 2K²
      iff 2εM r ≥ (1 + 2ε²)M - 2K².
    If the RHS is ≤ 0 it holds; otherwise square once more:
      8ε²M² ≥ ((1 + 2ε²)M - 2K²)².
    """
    eps = Fraction(eps)
    M = Fraction(M)
    K = Fraction(K)
    if eps <= 0:
        return False, "eps must be positive"
    if K < 0 or M < 0:
        return False, "negative parameter"
    # Check ε√2 ≥ 1  iff 2 ε² ≥ 1.
    if 2 * eps * eps >= 1:
        return True, "eps*sqrt(2) >= 1 (trivial)"
    # Need RHS <= 0 ? then true, else 8 eps² M² >= RHS².
    RHS = (1 + 2 * eps * eps) * M - 2 * K * K
    if RHS <= 0:
        return True, "linearized RHS <= 0"
    lhs = 8 * eps * eps * M * M
    rhs = RHS * RHS
    ok = lhs >= rhs
    return ok, f"8 eps^2 M^2 >= RHS^2 : {ok}"


def density_one_ineq_exact(M: int, K: int, eps: Fraction) -> tuple[bool, str]:
    """Decide (1 - ε)√M ≤ K exactly, for K ≥ 0, by rational squaring.
    If 1 - ε ≤ 0 the left side is ≤ 0 and the inequality holds; otherwise
    square both sides: (1 - ε)^2 M ≤ K^2.
    """
    eps = Fraction(eps)
    if K < 0 or M < 0:
        return False, "negative parameter"
    if eps >= 1:
        return True, "1 - eps <= 0"
    lhs = (1 - eps) ** 2 * M
    rhs = K * K
    return lhs <= rhs, f"(1-eps)^2 M <= K^2 : {lhs <= rhs}"


def shifted_density_one_witness(A, N: int, p: int):
    """Reconstruct the modular-translate construction for |A| <= 2."""
    assert is_prime(p) and 2 * N + 2 < p
    V = p * p - 1
    S0 = sorted(bose_chowla(p))
    A = sorted(set(A))
    assert len(A) <= 2 and all(1 <= a <= N for a in A)
    if len(A) == 2:
        a1, a2 = A
        d = a2 - a1
        assert d % (p + 1) != 0
        pos = {None: None}
        diff_map = {}
        for u in S0:
            for v in S0:
                if u != v:
                    diff_map[(u - v) % V] = (u, v)
        assert d in diff_map, "difference not covered"
        u, v = diff_map[d]
        t = (a1 - v) % V
        assert (v + t) % V == a1 and (u + t) % V == a2
    else:
        a0 = A[0] if A else 1
        s0 = S0[0]
        t = (a0 - s0) % V
    Sshift = sorted({(s + t) % V for s in S0})
    assert len(Sshift) == p
    assert all(a in Sshift for a in A)
    B = [x for x in Sshift if x > N]
    M = p * p - 2
    return {
        "A": A, "N": N, "p": p, "V": V, "t": t,
        "Sshift": Sshift, "B": B, "M": M,
        "size_union": len(set(A) | set(B)),
        "leading_dropped": len([x for x in Sshift if x <= N]),
    }


# ---------------------------------------------------------------------------
# Self-test: positive and negative controls
# ---------------------------------------------------------------------------
def run_self_test() -> tuple[bool, dict]:
    neg = {}
    # Positive control 1: small Bose–Chowla sets.
    pos_bc = [verify_bc(p) for p in (3, 5, 7, 11, 13)]
    # Positive control 2: separated-block extension with a concrete prefix.
    A_pos = [1, 2, 4, 8, 13]
    S_pos = bose_chowla(101)
    ext = verify_extension(A_pos, S_pos, L=101 * 101 - 2)
    assert ext["ok"], ext["checks"]
    # Positive control 3: exact density inequality for this concrete witness
    # (eps = 1/8; for this small prefix the Lean proof would choose a larger prime).
    ok_d, why_d = density_ineq_exact(ext["M"], ext["size_union"], Fraction(1, 8))
    pos_density = ok_d
    # Positive control 4: modular-translate density-one construction for |A| = 2.
    wd = shifted_density_one_witness([1, 4], 10, 211)
    ok_d1, why_d1 = density_one_ineq_exact(wd["M"], wd["size_union"], Fraction(1, 10))
    pos_density_one = ok_d1 and len(wd["A"]) == 2 and wd["size_union"] >= 211 - 21

    # Negative control 1: corrupt a Bose–Chowla set (duplicate entry) -> rejected.
    S = bose_chowla(7)
    corrupted = list(S)
    corrupted[0] = corrupted[1]
    neg["corrupted_bc_duplicate_rejected"] = not bc_valid(corrupted, 7)
    # Negative control 2: non-Sidon prefix A = {1,2,3} rejected by is_sidon.
    neg["non_sidon_prefix_rejected"] = not is_sidon([1, 2, 3])
    # Negative control 3: undeleted translated block (B0 instead of B) must fail Sidon
    # for the MAJORITY of a prefix with collisions; check for A_pos with small block p=29:
    A_neg = [1, 2, 4, 8, 13]
    S_small = bose_chowla(29)
    B, M, t, B0, D, Sig = lean_extension(A_neg, S_small, L=29 * 29 - 2)
    neg["undeleted_block_rejected"] = not is_sidon(A_neg + B0)
    # Negative control 4: too-small shift t = N+1 breaks separation (either range or Sidon).
    N = max(A_neg)
    t_bad = N + 1
    B0_bad = [s + t_bad for s in S_small]
    B_bad = [
        b for b in B0_bad
        if all((b2 == b or abs(b - b2) not in D) and (b + b2) not in Sig for b2 in B0_bad)
    ]
    # With t_bad = N+1 the block overlaps A; this is not a valid separated block:
    # either the range condition or Sidon fails.
    neg["small_shift_rejected"] = not (
        all(b > N for b in B_bad) and is_sidon(A_neg + B_bad)
    )
    # Negative control 5: too-small density budget K must be rejected by the exact check.
    ok_bad, _ = density_ineq_exact(ext["M"], 0, Fraction(1, 20))
    neg["too_small_density_budget_rejected"] = not ok_bad
    # Negative control 6: invalid (even / composite) prime rejected by Bose–Chowla.
    try:
        bose_chowla(9)
        bc_composite_rejected = False
    except ValueError:
        bc_composite_rejected = True
    neg["composite_bose_chowla_rejected"] = bc_composite_rejected
    # Negative control 7: density-one budget one short of the threshold is rejected.
    ok_bad_d1, _ = density_one_ineq_exact(211 * 211 - 2, 189, Fraction(1, 10))
    neg["density_one_budget_rejected"] = not ok_bad_d1
    # Negative control 8: multiples of p+1 are missing from the bcSet difference set.
    S31 = bose_chowla(31)
    V31 = 31 * 31 - 1
    diffs31 = {(u - v) % V31 for u in S31 for v in S31 if u != v}
    neg["missing_difference_cover_rejected"] = (32 not in diffs31) and (3 in diffs31)

    positive_ok = (bool(pos_bc) and ext["ok"] and pos_density and pos_density_one)
    negative_ok = all(neg.values())
    info = {
        "positive_controls": {
            "bose_chowla": pos_bc,
            "extension": {k: ext[k] for k in
                          ("ok", "N", "L", "t", "M", "size_A", "size_S", "size_B",
                           "size_union", "deleted")},
            "density_ineq": {"holds": pos_density, "why": why_d},
            "density_one_witness": {
                "p": 211, "N": 10, "M": wd["M"], "size_union": wd["size_union"],
                "holds": ok_d1, "why": why_d1},
        },
        "negative_controls": neg,
        "positive_control_passed": positive_ok,
        "negative_controls_passed": negative_ok,
    }
    return (positive_ok and negative_ok), info


# ---------------------------------------------------------------------------
# Verify: Lean source audit + independent recomputation
# ---------------------------------------------------------------------------
def audit_lean_source() -> dict:
    src = LEAN.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    forbidden = {
        "sorry": bool(re.search(r"\bsorry\b", stripped)),
        "admit": bool(re.search(r"\badmit\b", stripped)),
        "native_decide": bool(re.search(r"\bnative_decide\b", stripped)),
        "implemented_by": bool(re.search(r"\bimplemented_by\b", stripped)),
        "extern": bool(re.search(r"\bextern\b", stripped)),
        "axiom": bool(re.search(r"^\s*axiom\b", stripped, flags=re.M)),
        "unsafe": bool(re.search(r"\bunsafe\b", stripped)),
        "debug_option": bool(re.search(r"\bset_option\s+debug\.", stripped)),
        "opaque": bool(re.search(r"^\s*opaque\b", stripped, flags=re.M)),
    }
    facts = {
        "main_theorem": "theorem erdos_44_one_div_sqrt_two" in src,
        "density_one_theorem":
            "theorem erdos_44_density_one_of_card_le_two" in src,
        "modular_sidon": "def ModSidon" in src and "lemma bcSet_modSidon" in src,
        "difference_cover": "lemma bcSet_diff_cover" in src,
        "shift_pair": "lemma shift_contains_pair" in src,
        "namespace": "namespace Erdos44Quantitative" in src,
        "bose_chowla_theorem": "theorem exists_sidon_finset" in src,
        "separated_lemma": "theorem extend_separated" in src,
        "card_budget": "4 * A.card ^ 2" in src,
        "shift_constant": "L + 3 * N + 2" in src,
        "block_bound": "2 * L + 3 * N + 2" in src,
        "bose_chowla_range": "p ^ 2 - 1" in src,
        "bertrand": "Nat.exists_prime_lt_and_le_two_mul" in src,
        "isSidon_upstream_import": "FormalConjecturesForMathlib.Combinatorics.Basic" in src,
    }
    return {
        "ok": (not any(forbidden.values())) and all(facts.values()),
        "forbidden_tokens": forbidden,
        "facts": facts,
        "path": str(LEAN.name),
    }


def run_verify() -> tuple[bool, dict]:
    checks = {}
    lean_audit = audit_lean_source()
    assert lean_audit["ok"], lean_audit
    checks["lean_source_audit"] = lean_audit

    # Independent recomputation 1: Bose–Chowla sets for a range of primes.
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 83, 101, 257)
    bc = [verify_bc(p) for p in primes]
    checks["bose_chowla_recomputed"] = bc

    # Independent recomputation 2: separated-block extensions for concrete
    # Sidon prefixes, including the Alexeev–Mixon seed [1,2,4,8,13].
    S101 = bose_chowla(101)
    S257 = bose_chowla(257)
    prefixes = {
        "alexeev_mixon": [1, 2, 4, 8, 13],
        "singleton": [1],
        "pair": [1, 3],
        "greedy_8": [1, 2, 4, 8, 13, 21, 31, 45],
    }
    exts = {}
    for name, A in prefixes.items():
        for p, S in ((101, S101), (257, S257)):
            e = verify_extension(A, S, L=p * p - 2)
            assert e["ok"], (name, p, e["checks"])
            exts[f"{name}__p{p}"] = {
                k: e[k] for k in ("ok", "N", "L", "t", "M", "size_A", "size_S",
                                  "size_B", "size_union", "deleted",
                                  "forbidden_diffs", "forbidden_sums")
            }
    checks["separated_extension_recomputed"] = exts

    # Independent recomputation 3: exact final analytic inequality for the
    # witness N = 1, A = {1}, ε = 1/10, p = 83 (the Lean proof requires p > 8N²/ε,
    # and 83 > 80; |A∪B| = 84 and M = 13779 are computed by the checker).
    A_wit = [1]
    S_wit = bose_chowla(83)
    e_wit = verify_extension(A_wit, S_wit, L=83 * 83 - 2)
    assert e_wit["ok"], e_wit["checks"]
    eps = Fraction(1, 10)
    K_bound = 83 - 4 * 1 * 1  # the Lean proof's guarantee |A∪B| ≥ p - 4|A|²
    ok_bound, why_bound = density_ineq_exact(e_wit["M"], K_bound, eps)
    ok_actual, why_actual = density_ineq_exact(e_wit["M"], e_wit["size_union"], eps)
    ok_witness = (
        e_wit["M"] == 2 * (83 * 83 - 2) + 3 * 1 + 2
        and e_wit["size_union"] >= K_bound
        and ok_bound and ok_actual
    )
    assert ok_witness, (e_wit["M"], K_bound, why_bound, why_actual)
    checks["witness_density_exact"] = {
        "N": 1, "A": A_wit, "p": 83, "eps": "1/10",
        "M": e_wit["M"], "size_union": e_wit["size_union"],
        "K_proof_bound": K_bound,
        "ineq_from_proof_bound": {"holds": ok_bound, "why": why_bound},
        "ineq_from_actual_size": {"holds": ok_actual, "why": why_actual},
        "lean_hypothesis_p_gt_8N2_over_eps": 83 > 8 * 1 * 1 * 10,
    }

    # Independent recomputation 4: exact density inequality for the
    # concrete extension of the N=13 prefix with p=101 (eps=1/8; the actual
    # extension has |A∪B|=86 in M=20439, density ~0.6016 > 1/sqrt2 - 1/8).
    e13 = verify_extension([1, 2, 4, 8, 13], S101, L=101 * 101 - 2)
    eps13 = Fraction(1, 8)
    ok13, why13 = density_ineq_exact(e13["M"], e13["size_union"], eps13)
    assert ok13, (e13["M"], e13["size_union"], why13)
    checks["density_exact_prefix13_p101"] = {
        "M": e13["M"], "size_union": e13["size_union"],
        "eps": "1/8", "holds": ok13, "why": why13,
        "density_float": round(e13["size_union"] / e13["M"] ** 0.5, 6),
    }
    # and for the analytic proof chain at a prime satisfying p > 8N²/eps:
    # N=13, eps=1/2 => p > 2704; p=3001 is prime.  K = p - 4N², M = 2(p²-2)+3N+2.
    p_chain, N_chain, eps_chain = 3001, 13, Fraction(1, 2)
    M_chain = 2 * (p_chain * p_chain - 2) + 3 * N_chain + 2
    K_chain = p_chain - 4 * N_chain * N_chain
    ok_chain, why_chain = density_ineq_exact(M_chain, K_chain, eps_chain)
    assert is_prime(p_chain) and p_chain > 8 * N_chain * N_chain / eps_chain
    assert ok_chain, (M_chain, K_chain, why_chain)
    checks["analytic_proof_chain_N13_p3001"] = {
        "N": N_chain, "p": p_chain, "eps": "1/2", "M": M_chain, "K": K_chain,
        "p_gt_8N2_over_eps": True, "holds": ok_chain, "why": why_chain,
    }

    # Independent recomputation 4b: density-one modular translate construction
    # for prefixes of size <= 2 (concrete witnesses, exact Fraction inequality).
    d1_checks = {}
    for name, A_chk, p_chk in (
        ("pair_1_4_p211", [1, 4], 211),
        ("pair_1_9_p211", [1, 9], 211),
        ("singleton_7_p83", [7], 83),
        ("empty_p83", [], 83),
    ):
        w = shifted_density_one_witness(A_chk, 10, p_chk)
        # verify the shifted set is Sidon as integers and A ∪ B is posted inside it
        assert is_sidon(w["Sshift"])
        assert all(1 <= x <= w["M"] for x in w["B"])
        assert all(x > 10 for x in w["B"])
        union = sorted(set(w["A"]) | set(w["B"]))
        assert is_sidon(union)
        assert len(union) >= p_chk - 21
        ok, why = density_one_ineq_exact(w["M"], len(union), Fraction(1, 10))
        assert ok, (name, why)
        d1_checks[name] = {
            "A": A_chk, "p": p_chk, "M": w["M"], "B_size": len(w["B"]),
            "union_size": len(union), "dropped_le_N": w["leading_dropped"],
            "ineq_1_minus_1_over_10_holds": ok, "why": why,
        }
    checks["density_one_small_prefix_witnesses"] = d1_checks

    # Independent recomputation 5: asymptotic sanity of the bound.
    ratios = []
    for p in (83, 101, 257):
        M = 2 * (p * p - 2) + 3 + 2
        ratios.append({"p": p, "M": M, "p_over_sqrt_M_approx":
                       round(p / (M ** 0.5), 6),
                       "one_over_sqrt2": round(1 / 2 ** 0.5, 6)})
    checks["asymptotic_sanity"] = ratios

    return True, {
        "independent_recomputation": True,
        "independent_method": (
            "from-scratch GF(p²) Bose–Chowla construction + separated-block "
            "enumeration in stdlib Python + exact Fraction squaring for the final "
            "density inequality (no floating point in any decision)"
        ),
        "checks": checks,
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Independent checker for Erdős #44 partial (separated-block + Bose–Chowla, Lean 4)")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--verify", action="store_true")
    args = ap.parse_args()
    if not args.self_test and not args.verify:
        args.self_test = True
        args.verify = True
    try:
        st_ok, st_info = run_self_test()
    except Exception as exc:  # any crash is a rejection
        st_ok, st_info = False, {
            "positive_control_passed": False,
            "negative_controls_passed": False,
            "error": repr(exc),
        }
    if args.self_test and not st_ok:
        print(json.dumps({"verdict": "rejected", "stage": "self_test", **st_info}, indent=2))
        (HERE / "report.json").write_text(
            json.dumps({"verdict": "rejected", "stage": "self_test", **st_info}, indent=2) + "\n")
        return 1
    if not args.verify:
        print(json.dumps({"verdict": "self_test_ok", **st_info}, indent=2))
        return 0
    try:
        ver_ok, ver_info = run_verify()
    except Exception as exc:
        ver_ok, ver_info = False, {"independent_recomputation": False, "error": repr(exc)}
    report = {
        "problem": 44,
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
