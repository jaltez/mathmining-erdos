# Erdős Problem #1013 — Partial Result: From-Scratch Lean 4 Formalization of Shearer's Bound, Graver–Yackel, Exact Small Values, and Sharper Ramsey Lower Bounds for $h_3(7)\dots h_3(12)$

## Claim Type & Scope
**PARTIAL** (the main open conjectures of Erdős #1013 — finding the exact asymptotic constant for $h_3(k)$ and proving $h_3(k+1)/h_3(k) \to 1$ — remain **open**).

All Lean 4 proofs (`lean/Erdos1013.lean`), computational verification scripts (`verify/check.py`), and search programs (`experiments/`) in this bundle were authored **100% from scratch** with no copied third-party Lean code.

## Summary of Contributions

### 1. Unconditional Lean 4 Kernel-Verified Theorems (`lean/Erdos1013.lean`)
Compiled against pinned `FormalConjectures.ErdosProblems.«1013»` (`formal-conjectures@9097e2f9`, Lean `v4.33.1`), zero errors, zero warnings, zero `sorry`, no `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Exact Upstream Variant (`Erdos1013Proof.erdos_1013_graver_yackel`):**
   Definitionally matches `Erdos1013.erdos_1013.variants.graver_yackel`:
   $$\exists c > 0,\ \forall^\infty k \in \mathbb{N},\quad c \cdot \frac{\log k}{\log\log k} \cdot k^2 \le h_3(k).$$
2. **Asymptotic Lower Bound Strengthening `graver_yackel` (`Erdos1013Proof.h3_quarter_lower`):**
   $$\forall \varepsilon > 0,\ \forall^\infty k \in \mathbb{N},\quad \left(\frac{1}{4} - \varepsilon\right) k^2 \log k \le h_3(k),$$
   along with the all-$k$ quadratic bound `h3_quad_lower`: $k^2/16 \le h_3(k)$ for every $k \in \mathbb{N}$. (This strictly strengthens `graver_yackel` unconditionally in Lean 4 via Shearer's 1983 method, while remaining weaker than the known Davies–Illingworth 2022 constant $1/2$ in `erdos_1013.variants.lower`.)
3. **Shearer's 1983 Independence Number Theorem (`Erdos1013Proof.shearer_indep_bound`):**
   Proved completely from scratch in Lean 4 using the singularity-free integral representation
   $$f(x) = \int_0^1 \frac{1 - t}{1 + (x - 1)t}\,dt \quad (x > 0), \qquad f(0) = 1,$$
   which eliminates the $x = 1$ removable singularity, verifies the ODE $(1+x)f(x) + (x^2-x)f'(x) = 1$ uniformly via the Fundamental Theorem of Calculus (`shearer_ode`), proves convexity (`shearerF_tangent`), and closes the induction via triangle-free neighborhood edge-removal double counting (`triangleFree_delete_closedNbhd_deg_sum`) and Cauchy–Schwarz. As a direct corollary (`triangleFree_exists_indep_log`), every triangle-free graph on $n \ge 9$ vertices has $\alpha(G)^2 \ge n(\frac{1}{2}\log n - \frac{3}{2})$.
4. **Mycielski Construction & Nonemptiness (`exists_triangleFree_chromaticNumber_eq`, `h3_mycielski_le`):**
   Proves that the defining `sInf` set of `Erdos1013.h3 k` is nonempty for every $k \in \mathbb{N}$ and establishes $h_3(k+1) \le 2 h_3(k) + 1$ for $k \ge 1$.
5. **Exact Small Values & Structural Deletion Recurrences:**
   - `h3_zero : h3 0 = 0`, `h3_one : h3 1 = 1`, `h3_two : h3 2 = 2`, `h3_three : h3 3 = 5`, `h3_four_le : h3 4 ≤ 11`.
   - `h3_mono`, `h3_indep_step` ($h_3(k) + |I| \le n$), `h3_deg_step` ($h_3(k) + \deg(v) + 1 \le n$ for $k \ge 2$), and `h3_ramsey_boot` ($R(3, t) \le R \land R \le h_3(k+1) \implies h_3(k) + t \le h_3(k+1)$).

### 2. Sharper Conditional Finite Lower Bounds for $h_3(7)\dots h_3(12)$ (`Erdos1013Proof.h3_ramsey_table`)
Applying `h3_ramsey_boot` iteratively from the known bound $h_3(6) \ge 33$ (Goedgebeur 2020 Claim 8 + Abrishami–Erfanian 2023 Theorem 3) and the published Ramsey upper bounds $R(3, 8) \le 28$, $R(3, 9) \le 36$, $R(3, 10) \le 42$, $R(3, 11) \le 50$, $R(3, 12) \le 59$, $R(3, 14) \le 77$, $R(3, 15) \le 87$, $R(3, 16) \le 98$ (Goedgebeur–Radziszowski 2013, `arXiv:1210.5826v4`; Lesser) strictly improves the Exoo–Goedgebeur (2019, `arXiv:1805.06713v4`) Table 1 ($k = 7, 8$) and Lemma 1 Kostochka-recurrence ($k = 9\dots 12$) baseline for every $k = 7\dots 12$:

| $k$ | Exoo–Goedgebeur (2019) Table 1 / Lemma 1 | New Ramsey bootstrap (`h3_ramsey_table`) | Gain |
|---:|---:|---:|---:|
| 7 | 41 | **43** | +2 |
| 8 | 51 | **54** | +3 |
| 9 | 63 | **66** | +3 |
| 10 | 76 | **80** | +4 |
| 11 | 91 | **95** | +4 |
| 12 | 107 | **111** | +4 |

In `lean/Erdos1013.lean`, `h3_ramsey_table` takes `33 ≤ Erdos1013.h3 6` and the eight `Ramsey3Upper t R` predicates as **explicit theorem hypotheses** (zero axioms introduced).

### 3. Independent Computational Verification & Labeled Witnesses (`verify/check.py`)
An independent from-scratch Python verifier (`verify/check.py`, not reusing any C++ search code) passes `--self-test` and `--verify` (`verify/report.json`, `verdict: "accepted"`):
- Independently recomputes the Ramsey bootstrap table by two distinct methods (monotone fixed-point closure vs. explicit chain) and confirms negative controls (downgrading $h_3(6)$ to $32$ fails to reach $43$; asserting $h_3(7) \ge 44$ is rejected).
- Verifies Shearer's ODE symbolically (`sympy`) and numerically (20,000-subinterval Simpson quadrature, max ODE error $< 5 \times 10^{-12}$, max closed-form error $< 3 \times 10^{-14}$).
- Independently checks `C_5`, Grötzsch `M(C_5)`, and two independently generated triangle-free 5-chromatic labeled witnesses from our C++ searcher (`G22`: `U?CHGAQ|@RG@XGAty@HHHQ?FJ?RP???sMtCHcpa_`, $n=22, m=72, \Delta=8$, matching the classical $h_3(5) = 22$ of Jensen–Royle 1995; `G25`: ``XFw@???pjAB?@JBiWw?_ECobFcBBG_v??Ggw`BAS?CFCAf@GSOE``, $n=25, m=86, \Delta=7$) using two graph6 decoders, two independent SAT solvers (`Cadical195` and `Glucose42`), explicit 5-coloring edge checks, Shearer $\alpha(G)$ bounds, and mutation negative controls.

## Verification Artifacts
- Lean kernel & upstream type audit: `verify/lean_report.json` (`verdict: "accepted"`, theorem `Erdos1013Proof.erdos_1013_graver_yackel`, axioms `[propext, Classical.choice, Quot.sound]`).
- Full 17-theorem axiom audit: `verify/axioms_all.txt`.
- Independent Python verifier & report: `verify/check.py`, `verify/report.json`.
- Blind cross-family adversarial reviews: `reviews/adversarial_omp.md` (DeepSeek V4.1 Flash) and `reviews/adversarial_neon.md` (cold Gemini Neon).

## AI & Tooling Disclosure
Antigravity (Gemini 4 Neon) designed and wrote 100% of `lean/Erdos1013.lean`, the C++/SAT search probes (`experiments/`), the independent verifier (`verify/check.py`), and all documentation from scratch. Mechanical verification was performed by Lean `v4.33.1` (`tools/check_lean.sh`), `sympy`, `networkx`, `CaDiCaL 1.9.5`, and `Glucose 4.2`. Independent blind adversarial reviews were conducted by DeepSeek V4.1 Flash and a separate cold Gemini Neon instance.
