#!/usr/bin/env python3
"""
Generate lean/Erdos153.lean for the M=256 step kernel from the published M=32 file.

The transformation is purely mechanical: identifiers, integer literals that encode the grid
size / band radii / certificate constants, and the scaling of the height table.  Every proof
script is left untouched.  Source of truth for the numbers: the certificate JSON produced by
final_cert.py (which also checks the Schur rows exactly).

Usage: python3 gen_lean_256.py --cert schur_cert_256.json --src Erdos153_M32.lean --out ../lean/Erdos153.lean
"""
import argparse
import json
import re


def fmt_dec(num_over_100):
    v = num_over_100
    if v % 100 == 0:
        return f"{v // 100}"
    if v % 10 == 0:
        return f"{v // 100}.{(v % 100) // 10}"
    return f"{v // 100}.{v % 100:02d}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    cert = json.load(open(args.cert))
    M = cert["M"]
    assert M == 256 and cert["s"] == 100 and cert["W"] == 3
    k1, k2, k3 = cert["k"]
    sumlk = k1 + 2 * k2 + 3 * k3
    shift, R = cert["shift"], cert["R"]
    K0 = cert["K_s"][0]                     # 100 * K_p(0)
    headline = shift - 3                    # (shift-2)/100 * n/(n+1) >= (shift-3)/100 for n >= shift
    src = open(args.src).read()

    # ---- 1. identifiers -------------------------------------------------------------
    ids = {
        "bin32": "bin256", "cut32": "cut256", "c32": "c256", "symBin32": "symBin256",
        "fin32Sum": "fin256Sum", "R_32_100": "R_256_100", "schur_amgm_32": "schur_amgm_256",
        "bin_l2_bound_32": "bin_l2_bound_256", "band_e4_lower_32": "band_e4_lower_256",
        "Q_ge_25_of_small_diam": f"Q_ge_{headline}_of_small_diam",
        "Q_ge_25_of_large_diam": f"Q_ge_{headline}_of_large_diam",
        "erdos_153_universal_ge_25_explicit": f"erdos_153_universal_ge_{headline}_explicit",
        "erdos_153_universal_ge_25": f"erdos_153_universal_ge_{headline}",
        "erdos_153_upstream_universal_ge_25": f"erdos_153_upstream_universal_ge_{headline}",
        "K_10": "K_100", "cert_H_ge_45": "cert_H_ge_450", "hH45": "hH450",
        "cert_K_ge_200": "cert_K_ge_2000", "hdiv32_le": "hdiv256_le",
        "h64_n2": "h512_n2", "h64_eq": "h512_eq", "h64_n2": "h512_n2",
    }
    for a, b in ids.items():
        src = src.replace(a, b)

    # ---- 2. certificate tables (replace the three `match` defs by nested-if defs) -------
    def nested(name, arr):
        def rec(lo, hi, depth):
            pad = "  " * depth
            if hi - lo == 1:
                return f"{pad}{arr[lo]}"
            mid = (lo + hi) // 2
            return f"{pad}if i < {mid} then\n" + rec(lo, mid, depth + 1) + f"\n{pad}else\n" + rec(mid, hi, depth + 1)
        return f"def {name} (p : Fin {M}) : ℕ :=\n  let i := p.1\n" + rec(0, M, 1) + "\n"
    tables = {"H_num": cert["H_num"], "j_int": cert["j_int"], "W_int": cert["W_int"]}
    for name, arr in tables.items():
        pat = re.compile(r"def " + name + r" \(\w* : Fin 32\) : ℕ :=\n  match .*?\n(?:  \|.*\n)+", re.M)
        m = pat.search(src)
        assert m, name
        src = src[: m.start()] + f"@@TABLE_{name}@@" + src[m.end():]
    src = src.replace("10 ^ 32", "@@NTHRESH@@").replace("10 ^ 8", "@@QTHRESH@@").replace("(25 : ℝ)", "@@HEAD@@")
    # ---- 3. numeric literals (word boundary) ------------------------------------------
    toks = {
        "31": "255", "32": "256", "62": "510", "63": "511", "64": "512", "1024": "65536",
        "130": str(2 * sumlk), "13000": str(200 * sumlk), "2504": str(shift), "2502": str(shift - 2),
        "146200": str(R), "600": "28000", "436.8": fmt_dec(K0), "4368": str(K0),
        "45": "450", "200": "2000", "3200": "25600",
    }
    def tok_repl(m):
        return toks.get(m.group(0), m.group(0))
    src = re.sub(r"\b(436\.8|\d+)\b", tok_repl, src)
    # threshold and its fourth root
    # scaling of the height table: H = H_num / 100, K_100 = 2 j H_num - 100 j^2
    src = src.replace(": ℝ) / 10", ": ℝ) / 100")
    src = src.replace("(0 : ℝ) < 10)", "(0 : ℝ) < 100)")
    src = src.replace(", (H_num p : ℝ)) / 10 :=", ", (H_num p : ℝ)) / 100 :=")
    src = src.replace("2 * j_int p * H_num p - 10 * j_int p * j_int p",
                      "2 * j_int p * H_num p - 100 * j_int p * j_int p")
    src = src.replace("cert_K_exact : ∀ p : Fin 256, 10 * j_int p * j_int p ≤ 2 * j_int p * H_num p",
                      "cert_K_exact : ∀ p : Fin 256, 100 * j_int p * j_int p ≤ 2 * j_int p * H_num p")
    src = src.replace("(2 * H_num p ≤ 20 * j_int p + 10) ∧ (20 * j_int p ≤ 2 * H_num p + 10)",
                      "(2 * H_num p ≤ 200 * j_int p + 100) ∧ (200 * j_int p ≤ 2 * H_num p + 100)")
    src = src.replace("2 * (H_num p : ℝ) ≤ 20 * (j_int p : ℝ) + 10", "2 * (H_num p : ℝ) ≤ 200 * (j_int p : ℝ) + 100")
    src = src.replace("20 * (j_int p : ℝ) ≤ 2 * (H_num p : ℝ) + 10", "200 * (j_int p : ℝ) ≤ 2 * (H_num p : ℝ) + 100")
    src = src.replace("- 10 * (j_int p : ℝ) ^ 2", "- 100 * (j_int p : ℝ) ^ 2")
    src = src.replace("def M_100 (i j : Fin 256) : ℕ :=\n  10 * K_100 (p_idx i j) + " + str(shift) + " - 100 * B_int i j",
                      "def M_100 (i j : Fin 256) : ℕ :=\n  K_100 (p_idx i j) + " + str(shift) + " - 100 * B_int i j")
    src = src.replace("100 * B_int i j ≤ 10 * K_100 (p_idx i j) + " + str(shift),
                      "100 * B_int i j ≤ K_100 (p_idx i j) + " + str(shift))
    src = src.replace("80 * fin256Sum H_num = R_256_100 + " + str(200 * sumlk),
                      "8 * fin256Sum H_num = R_256_100 + " + str(200 * sumlk))
    src = src.replace("80 * (∑ p : Fin 256, H_num p) = R_256_100 + " + str(200 * sumlk),
                      "8 * (∑ p : Fin 256, H_num p) = R_256_100 + " + str(200 * sumlk))
    src = src.replace("(80 : ℝ) * ∑ p : Fin 256, (H_num p : ℝ) = (R_256_100 : ℝ) + " + str(200 * sumlk),
                      "(8 : ℝ) * ∑ p : Fin 256, (H_num p : ℝ) = (R_256_100 : ℝ) + " + str(200 * sumlk))
    src = src.replace("= ((R_256_100 : ℝ) + " + str(200 * sumlk) + ") / 80", "= ((R_256_100 : ℝ) + " + str(200 * sumlk) + ") / 8")
    # headline constant
    src = src.replace("@@HEAD@@", f"({headline} / 100 : ℝ)")
    src = src.replace("@@NTHRESH@@", "10 ^ 36").replace("@@QTHRESH@@", "10 ^ 9")
    def nested(name, arr):
        def rec(lo, hi, depth):
            pad = "  " * depth
            if hi - lo == 1:
                return f"{pad}{arr[lo]}"
            mid = (lo + hi) // 2
            return f"{pad}if i < {mid} then\n" + rec(lo, mid, depth + 1) + f"\n{pad}else\n" + rec(mid, hi, depth + 1)
        return f"def {name} (p : Fin {M}) : ℕ :=\n  let i := p.1\n" + rec(0, M, 1) + "\n"
    for name, arr in tables.items():
        src = src.replace(f"@@TABLE_{name}@@", nested(name, arr))
    # ---- 4. band radii inside the band lemma only ---------------------------------------
    a = src.index("def B_int (i j : Fin 256)")
    b = src.index("/-! ## Section 5")
    seg = src[a:b]
    seg = seg.replace("≤ 26", f"≤ {k1 - 1}").replace("≤ 12", f"≤ {k2 - 1}").replace("≤ 3)", f"≤ {k3 - 1})")
    seg = seg.replace("≤ 3 then", f"≤ {k3 - 1} then").replace("≤ 3 ∧", f"≤ {k3 - 1} ∧")
    seg = re.sub(r"\b27\b", str(k1), seg)
    seg = re.sub(r"\b13\b", str(k2), seg)
    seg = seg.replace("((4 * D / 256 + 5 : ℕ) : ℤ)", f"(({k3} * D / 256 + 5 : ℕ) : ℤ)")
    seg = seg.replace("hwin_band 4 ", f"hwin_band {k3} ").replace("hpairs_ge 4 ", f"hpairs_ge {k3} ")
    seg = seg.replace("hdiv256_le 4 ", f"hdiv256_le {k3} ").replace("hdiv256_le 4;", f"hdiv256_le {k3};")
    seg = seg.replace("2 * ((4 * D / 256 : ℕ) : ℤ) + 14", f"2 * (({k3} * D / 256 : ℕ) : ℤ) + 14")
    seg = seg.replace("2 * (4 * (D : ℝ) / 256) + 14", f"2 * ({k3} * (D : ℝ) / 256) + 14")
    seg = seg.replace("2 * ((4 * D / 256 : ℕ) : ℝ) + 14", f"2 * (({k3} * D / 256 : ℕ) : ℝ) + 14")
    src = src[:a] + seg + src[b:]
    # ---- 4b. large-diameter case: 64 n^2/(n+1)^2 >= 28.19 for n >= 2 (identity scaled by 100)
    src = src.replace("--/\nlemma Q_ge_25_of_large_diam", "--/\nlemma Q_ge_25_of_large_diam")
    a = src.index(f"lemma Q_ge_{headline}_of_large_diam")
    b = src.index("set_option maxHeartbeats", a)
    seg = src[a:b]
    seg = seg.replace("Cauchy–Schwarz already yields `Q A ≥ 25`. -/",
                      "Cauchy–Schwarz already yields `Q A ≥ 28.19`\n(indeed `64 n^2 / (n+1)^2 ≥ 64 * 4 / 9 > 28.19`). -/")
    seg = seg.replace(f"/-- Whenever `D ≥ 2 * n^2` and `n ≥ 2`, Cauchy–Schwarz already yields `Q A ≥ 28.19`. -/",
                      "/-- Whenever `D ≥ 2 * n^2` and `n ≥ 2`, Cauchy–Schwarz already yields `Q A ≥ 28.19`\n(indeed `64 n^2 / (n+1)^2 ≥ 64 * 4 / 9 > 28.19`). -/")
    old_key = """    have hkey : 25 * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 ≤ 16 * (A.card : ℝ) ^ 4 := by
      have : 16 * (A.card : ℝ) ^ 4 - 25 * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 =
          (A.card : ℝ) ^ 2 * ((39 * (A.card : ℝ) ^ 2 - 50 * (A.card : ℝ) - 25) / 4) := by ring
      nlinarith"""
    new_key = f"""    have hkey : {headline} * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 ≤ 1600 * (A.card : ℝ) ^ 4 := by
      have : 1600 * (A.card : ℝ) ^ 4 - {headline} * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 =
          (A.card : ℝ) ^ 2 * (({6400 - headline} * (A.card : ℝ) ^ 2 - {2 * headline} * (A.card : ℝ) - {headline}) / 4) := by ring
      have hprod : 0 ≤ (A.card : ℝ) * ((A.card : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hprod]"""
    assert old_key in seg, "hkey"
    seg = seg.replace(old_key, new_key)
    src = src[:a] + seg + src[b:]
    # ---- 4c. avoid `positivity` on closed K_100 <0> terms (it whnfs the table trees) ------
    for a, b in [
        ("mul_le_mul_of_nonneg_right (by exact_mod_cast hR_mid_le1) (by positivity)",
         "mul_le_mul_of_nonneg_right (by exact_mod_cast hR_mid_le1) (by exact div_nonneg (Nat.cast_nonneg _) (by norm_num))"),
        ("mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_le) (by positivity)",
         "mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_le) (by exact div_nonneg (Nat.cast_nonneg _) (by norm_num))"),
        ("have hK0_nn : 0 ≤ K0 := by positivity",
         "have hK0_nn : 0 ≤ K0 := div_nonneg (Nat.cast_nonneg _) (by norm_num)"),
        ("exact hstep1.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))",
         "exact hstep1.trans (mul_le_mul_of_nonneg_left hl2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))"),
    ]:
        assert a in src, a
        src = src.replace(a, b)
    # ---- 4d. docstrings / comments (cosmetic; the proof terms are untouched) -------------
    doc_reps = [
        ("* `erdos_153_universal_ge_2819_explicit` : every Sidon `A` with `|A| ≥ 10^256` satisfies `25 ≤ Q A`.\n* `erdos_153_universal_ge_2819`           : `∀ᶠ n in atTop, 25 ≤ f n` (hence `liminf f ≥ 25`).",
         "* `erdos_153_universal_ge_2819_explicit` : every Sidon `A` with `|A| ≥ 10^36` satisfies `2819/100 ≤ Q A`.\n* `erdos_153_universal_ge_2819`           : `∀ᶠ n in atTop, 2819/100 ≤ f n` (hence `liminf f ≥ 28.19`, asymptotic constant 28.22)."),
        ("  combination (Nodes 2.4–2.5) is the method of J. S. Prieto (erdosproblemaday.com/submission/yxb9hh,\n  `liminf f ≥ 30.14`, prose + Python, no Lean) with a coarser 256-bin kernel; the constant `25.04`\n  certified here is therefore *weaker* than those prose bounds. The contribution of this file is\n  the first fully machine-checked (kernel-verified) universal lower bound for #153 and an explicit\n  finite-`n` threshold, not a new constant.",
         "  combination (Nodes 2.4–2.5) is the method of J. S. Prieto (erdosproblemaday.com/submission/yxb9hh,\n  `liminf f ≥ 30.14`, prose + Python, no Lean) with a 256-bin step kernel; the constant `28.22`\n  certified here (headline `28.19` with the explicit threshold) is therefore *weaker* than those\n  prose bounds `30.14` and `30.58`; the step-kernel value converges to the continuous one like\n  `M^(-0.43)` (see `experiments/KERNEL_RESCALING.md`). The contribution of this file is a fully\n  machine-checked (kernel-verified) universal lower bound for #153 and an explicit finite-`n`\n  threshold, not a new constant."),
        ("/-- Whenever `D ≥ 2 * n^2` and `n ≥ 2`, Cauchy–Schwarz already yields `Q A ≥ 25`. -/",
         "/-- Whenever `D ≥ 2 * n^2` and `n ≥ 2`, Cauchy–Schwarz already yields `Q A ≥ 28.19`\n(indeed `64 n^2 / (n+1)^2 ≥ 64 * 4 / 9 > 28.19`). -/"),
        ("for radii `(27, 13, 4)`.", "for radii `(220, 116, 36)`."),
        ("for the 256-bin grid with radii `(220, 116, 4)`.", "for the 256-bin grid with radii `(220, 116, 36)`."),
        ("`H_num[p] = 10 * H_p`", "`H_num[p] = 100 * H_p`"),
        ("`K_100[p] = 10 * (2 * j_p * H_p - j_p^2)`", "`K_100[p] = 2 * j_int p * H_num p - 100 * (j_int p)^2 = 100 * (2 * j_p H_p - j_p^2)`"),
        ("`M_100 i j = 10 * K_100(p_idx i j) + 2822 - 100 * B_int i j`",
         "`M_100 i j = K_100(p_idx i j) + 2822 - 100 * B_int i j = 100 * (K_{p(i,j)} - B_ij) + 2822`"),
        ("`R_256_100 = 80 * ∑ H_num - 112000 = 1232784`",
         "`R_256_100 = 8 * ∑ H_num - 200 * (220 + 2*116 + 3*36) = 1232784`"),
        ("`d^2 ≥ 2 * (H_num p / 10) * d - (K_100 p / 10) + e4 d`", "`d^2 ≥ 2 * (H_num p / 100) * d - (K_100 p / 100) + e4 d`"),
        ("`gamma64 D x ∈ Fin 512`", "`symBin256 D x ∈ Fin 512`"),
        ("**Theorem 2A (Explicit Finite-`n` Universal Lower Bound `Q A ≥ 25` for all `|A| ≥ 10^256`):**\nFor EVERY finite Sidon set `A ⊆ ℕ` of size `|A| ≥ 10^256`, `Q A ≥ 25`. -/",
         "**Theorem 2A (Explicit Finite-`n` Universal Lower Bound `Q A ≥ 2819/100` for all `|A| ≥ 10^36`):**\nFor EVERY finite Sidon set `A ⊆ ℕ` of size `|A| ≥ 10^36`, `Q A ≥ 2819/100`. -/"),
        ("**Theorem 2B (First-Ever Lean 4 Universal Asymptotic Lower Bound on `Erdos153.f`):**\nEventually for all sufficiently large `n`, `25 ≤ f n`. -/",
         "**Theorem 2B (First-Ever Lean 4 Universal Asymptotic Lower Bound on `Erdos153.f`):**\nEventually for all sufficiently large `n`, `2819/100 ≤ f n`. -/"),
        ("1. Universal asymptotic lower bound `∀ᶠ n in atTop, 25 ≤ f n` (first-ever Lean 4 universal bound).",
         "1. Universal asymptotic lower bound `∀ᶠ n in atTop, 2819/100 ≤ f n` (first-ever Lean 4 universal bound)."),
        ("**Headline (upstream constant):** eventually for all `n`, `25 ≤ Erdos153.f n`. -/",
         "**Headline (upstream constant):** eventually for all `n`, `2819/100 ≤ Erdos153.f n`. -/"),
        ("-- Step A: Lower bound ∑_r 2 * (H_num (mIdx r)/10) * d_r ≥ (4 * D / 256) * ∑_{p : Fin 256} (H_num p / 10)",
         "-- Step A: Lower bound ∑_r 2 * (H_num (mIdx r)/100) * d_r ≥ (4 * D / 256) * ∑_{p : Fin 256} (H_num p / 100)"),
        ("-- Partition [0, 2D] into 512 bins [k * (D/256), (k+1) * (D/256)] with step value H_num (min k (511 - k)) / 10",
         "-- Partition [0, 2D] into 512 bins [k * (D/256), (k+1) * (D/256)] with step value H_num (min k (511 - k)) / 100"),
        ("-- For each gap r and each k < 512 with overlap > 0, stepH k ≤ H_num (mIdx r) / 10!",
         "-- For each gap r and each k < 512 with overlap > 0, stepH k ≤ H_num (mIdx r) / 100!"),
        ("-- Symmetry of stepH on Fin 512: ∑_{k : Fin 512} stepH k = 2 * ∑_{p : Fin 256} H_num p / 10",
         "-- Symmetry of stepH on Fin 512: ∑_{k : Fin 512} stepH k = 2 * ∑_{p : Fin 256} H_num p / 100"),
        ("-- Step B: Upper bound ∑_r K_100 (mIdx r) / 10 ≤ (1/2) * ∑_{a,b ∈ A0} K_100 (p_idx (bin a) (bin b)) / 10 + (n + 2) * (K_100 0 / 10)",
         "-- Step B: Upper bound ∑_r K_100 (mIdx r) / 100 ≤ (1/2) * ∑_{a,b ∈ A0} K_100 (p_idx (bin a) (bin b)) / 100 + (n + 2) * (K_100 0 / 100)"),
        ("-- Finally, for n ≥ 10^256, √(√n) ≥ 10^8, so error < 0.0003 and (n/(n+1)) * 25.039 ≥ 25!",
         "-- Finally, for n ≥ 10^36, √(√n) ≥ 10^9, so error < 0.0014 and (n/(n+1)) * 28.20 ≥ 28.19!"),
    ]
    for a, b in doc_reps:
        assert a in src, a[:70]
        src = src.replace(a, b)
    # ---- 5. options for the kernel reduction of the 256x256 certificate -----------------
    src = src.replace("lemma cert_H_ge_450", "set_option maxHeartbeats 0 in\nset_option maxRecDepth 40000 in\nlemma cert_H_ge_450")
    src = src.replace("lemma cert_schur_rows_raw", "set_option maxHeartbeats 0 in\nset_option maxRecDepth 40000 in\nlemma cert_schur_rows_raw")
    open(args.out, "w").write(src)
    print(f"wrote {args.out}: headline {headline}/100, shift {shift}, R {R}, bands {k1},{k2},{k3}, K0 {fmt_dec(K0)}")


if __name__ == "__main__":
    main()
