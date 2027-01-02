# Research Notes & AND-OR Proof Blueprint — Erdős Problem #1013

## 1. Objective & Originality Statement

All Lean 4 proofs in `lean/Erdos1013.lean` (1,716 lines, 90,617 bytes, SHA-256 `e16741566c9af9c8604571cac110e6eb50a28a27bdf9a6617f79166c6280de89`), all C++ search scripts in `experiments/`, and the independent Python verifier in `verify/check.py` were authored **100% from scratch** for this submission with zero copied third-party Lean code.

We target a **partial** result on Erdős #1013:
- **Unconditional Lean 4 theorems** (standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. Mycielski construction proving nonemptiness of `Erdos1013.h3 k` and `h3 (k + 1) ≤ 2 * h3 k + 1` for `k ≥ 1`.
  2. Exact small values `h3 0 = 0`, `h3 1 = 1`, `h3 2 = 2`, `h3 3 = 5`, and `h3 4 ≤ 11`.
  3. Structural deletion & Ramsey-bootstrap recurrences `h3_mono`, `h3_indep_step`, `h3_deg_step` (for `k ≥ 2`), and `h3_ramsey_boot`.
  4. **Shearer's 1983 Independence Number Theorem** (`shearer_indep_bound`) proved from scratch via the singularity-free integral representation $f(x) = \int_0^1 \frac{1-t}{1+(x-1)t}\,dt$.
  5. **Unconditional asymptotic lower bound** (`h3_quarter_lower`): $\forall \varepsilon > 0, \forall^\infty k, (1/4 - \varepsilon) k^2 \log k \le h_3(k)$.
  6. **Exact upstream theorem** (`erdos_1013_graver_yackel`): definitionally identical to `Erdos1013.erdos_1013.variants.graver_yackel` in pinned `FormalConjectures/ErdosProblems/1013.lean`.
- **Conditional Lean 4 finite lower-bound table (`h3_ramsey_table`):**
  Strictly improves the Exoo–Goedgebeur (2019) Table 1 ($k = 7, 8$) and Lemma 1 Kostochka-recurrence ($k = 9\dots 12$) baseline ($43, 54, 66, 80, 95, 111$ vs $41, 51, 63, 76, 91, 107$), proved unconditionally in Lean 4 **as an implication** from the explicitly stated hypotheses `33 ≤ h3 6` and `Ramsey3Upper t R` for `(t, R) ∈ {(8,28), (9,36), (10,42), (11,50), (12,59), (14,77), (15,87), (16,98)}`.

## 2. Gate 2 — Computation First (`experiments/`)

Before committing to the Lean 4 proof architecture, we ran local C++/SAT experiments (`experiments/search_tf_chrom.cpp`, `search_smooth.cpp`, `search_v2.cpp`, `search_sym.cpp`):
- **Independently generated $(5, 22)$ and $(5, 25)$ labeled witnesses `[d: computational-verified]`:**
  Using simulated annealing with a max-degree cap and smooth DSATUR-hardness objective (`search_smooth.cpp`), starting from random initial graphs, we independently generated in <2 seconds (note: $h_3(5) = 22$ is a classical theorem of Jensen–Royle 1995; these are newly generated labeled instances rather than new existence theorems, and are verified directly as concrete graph6 witnesses rather than replayed from a fixed PRNG seed):
  - `G22`: `U?CHGAQ|@RG@XGAty@HHHQ?FJ?RP???sMtCHcpa_` ($n = 22$, $m = 72$, $\delta = 5$, $\Delta = 8$, $\alpha = 8$, triangle-free, $\chi = 5$, matching optimal $h_3(5) = 22$).
  - `G25`: ``XFw@???pjAB?@JBiWw?_ECobFcBBG_v??Ggw`BAS?CFCAf@GSOE`` ($n = 25$, $m = 86$, $\delta = 6$, $\Delta = 7$, $\alpha = 8$, triangle-free, $\chi = 5$; note Goedgebeur 2020 proved no $(5, n)$-graph with $\Delta \le 6$ exists for $n \le 24$).
  Both are independently verified in `verify/check.py` using two distinct graph6 decoders and two independent SAT solvers (`Cadical195` and `Glucose42`), plus positive/negative mutation controls.
- **Honest negative probe — $(6, 39)$ and $(7, 76)$ walls `[d: computational-negative]`:**
  - Unsymmetrized (`search_v2.cpp`, 120s) and cyclic-symmetric (`search_sym.cpp` on `7×5+4`, `13×3`, `5×7+4`, 120s) searches for a triangle-free 6-chromatic graph on $n = 39$ vertices did not find a witness (noting a DSATUR-gaming artifact on `7×5+4` where DSATUR hit its 10,000-node cap while CaDiCaL still found 100+ 5-colorings in 3 ms).
  - Direct SAT 6-uncolorability checks (`Cadical195`, `Cadical300`, `Kissat404`) on Exoo–Goedgebeur's 77-vertex $(7, 77)$-graph hit 500k conflicts (~6–9 s) without closing UNSAT, matching the 2018 Stevin Supercomputer report (~89–100 CPU-hours).
- **Ramsey bootstrap discovery `[a: elementary-rigorous]`:**
  Comparing Exoo–Goedgebeur's Kostochka recurrence $n_4(k) \ge n_4(k-1) + \max(k, \lceil 3(k-2)/2 \rceil) + 1$ against direct independent-set removal `h3(k+1) ≥ h3(k) + α(G)` combined with the published $R(3, t)$ upper-bound table (`arXiv:1210.5826v4`) and $h_3(6) \ge 33$ immediately bootstraps strictly tighter lower bounds for every $k = 7\dots 12$:

| $k$ | Exoo–Goedgebeur (2019) Table 1 ($k \le 8$) / Lemma 1 ($k \ge 9$) | Our Ramsey bootstrap (`h3_ramsey_table`) | Gain | Triggering $R(3, t)$ chain |
|---:|---:|---:|---:|---|
| 6 | 32 | 33 *(input hypothesis)* | +1 | Goedgebeur 2020 Claim 8 + Abrishami–Erfanian 2023 |
| 7 | 41 | **43** | **+2** | $33 \ge R(3,8) \Rightarrow 41 \ge R(3,9) \Rightarrow 42 \ge R(3,10) \Rightarrow 43$ |
| 8 | 51 | **54** | **+3** | $43 \ge R(3,10) \Rightarrow 53 \ge R(3,11) \Rightarrow 54$ |
| 9 | 63 | **66** | **+3** | $54 \ge R(3,11) \Rightarrow 65 \ge R(3,12) \Rightarrow 66$ |
| 10 | 76 | **80** | **+4** | $66 \ge R(3,12) \Rightarrow 78 \ge R(3,14) \Rightarrow 80$ |
| 11 | 91 | **95** | **+4** | $80 \ge R(3,14) \Rightarrow 94 \ge R(3,15) \Rightarrow 95$ |
| 12 | 107 | **111** | **+4** | $95 \ge R(3,15) \Rightarrow 110 \ge R(3,16) \Rightarrow 111$ |

## 3. Gate 3 — AND-OR Proof Blueprint (`lean/Erdos1013.lean`)

Every node in the proof DAG below is Lean 4 kernel-verified (`tools/check_lean.sh` + `verify/axioms_all.txt`) with standard axioms `[propext, Classical.choice, Quot.sound]`:

- **Node 1 `[a: elementary-rigorous]` — Graph & Coloring Infrastructure (lines 32–155):**
  `triangleFree_iff`, `neighborFinset_isIndep`, `colorable_of_indep_compl`, `colorable_of_closedNbhd_compl`, `chromaticNumber_eq_nat_of`, `colorable_comap_equiv`.
- **Node 2 `[a: elementary-rigorous]` — Mycielski Construction & Nonemptiness (lines 162–362):**
  `mycielski`, `mycielski_triangleFree`, `mycielski_colorable`, `mycielski_not_colorable` $\implies$ `exists_triangleFree_chromaticNumber_eq` $\implies$ `h3_set_nonempty`, `h3_spec`, `h3_mycielski_le` ($h_3(k+1) \le 2 h_3(k) + 1$ for $k \ge 1$).
- **Node 3 `[a: elementary-rigorous]` — Deletion & Ramsey Recurrences (lines 366–576):**
  `h3_le_of_chromaticNumber_ge` $\implies$ `h3_mono`, `h3_indep_step` ($h_3(k) + |I| \le n$), `h3_deg_step` ($h_3(k) + \deg(v) + 1 \le n$ for $k \ge 2$; tight because $K_2$ falsifies $k = 1$), `h3_ramsey_boot` ($R(3, t) \le R \land R \le h_3(k+1) \Rightarrow h_3(k) + t \le h_3(k+1)$).
  - **Node 3a `[b: rigorous modulo named published tables]` — `h3_ramsey_table` (lines 535–576):**
    Proves $h_3(7) \ge 43, \dots, h_3(12) \ge 111$ from explicit parameters `h6 : 33 ≤ h3 6` and `hR8..hR16` (Goedgebeur–Radziszowski 2013 `arXiv:1210.5826v4` / Lesser).
- **Node 4 `[a: elementary-rigorous]` — Exact Small Values (lines 581–703):**
  `le_h3`, `h3_zero`, `h3_one`, `h3_two`, `h3_three` ($C_5$ upper bound + max-degree-$\le 1$ 2-coloring + `h3_deg_step` lower bound), and `h3_four_le` ($h_3(4) \le 11$ via Mycielski on $C_5$).
- **Node 5 `[a: elementary-rigorous]` — Shearer's 1983 Theorem from Scratch (lines 708–1350):**
  - *Key design innovation:* define `shearerF x := if x ≤ 0 then 1 else ∫_0^1 (1-t)/(1+(x-1)t) dt` and `shearerG x := ∫_0^1 -((1-t)t)/(1+(x-1)t)^2 dt`. Since $1 + (x-1)t = (1-t) + xt > 0$ on $[0, 1]$ for all $x > 0$, there is **zero singularity at $x = 1$**!
  - `shearerG_nonpos` (line 741): $f'(x) \le 0$.
  - `shearerF_tangent` (line 754): exact algebraic integrand positivity proves convexity $f(x) + (y - x)f'(x) \le f(y)$ for all $x > 0, y \ge 0$.
  - `shearer_ode` (line 831): FTC on $\Phi(t) = -x t(1-t)/(1+(x-1)t)$ (which vanishes at $t = 0, 1$) proves $(1+x)f(x) + (x^2-x)f'(x) = 1$ uniformly for all $x > 0$.
  - `shearerF_antitone` (line 888), `shearerF_eq_of_gt_one` (line 918), `shearerF_ge_inv_add_one` (line 969, one-line corollary of `shearer_ode`), `shearerF_ge_log_sub_one_div` (line 980, $f(x) \ge (\ln x - 1)/x$ for $x \ge 3$).
  - `triangleFree_delete_closedNbhd_deg_sum` (line 1001): exact partition of ordered edges into $A_1, A_2, A_3$ shows deleting $N[v]$ removes exactly $2 \sum_{u \in N(v)} \deg(u)$ ordered edges.
  - `shearer_indep_bound` (line 1117): strong induction on $n$ averaging over $v \in \text{Fin } n$, using the variance identity $0 \le \sum (\deg u - d)^2$ (Cauchy–Schwarz) and `shearer_ode`.
- **Node 6 `[a: elementary-rigorous]` — Asymptotic Lower Bounds & Upstream Theorem (lines 1355–1714):**
  - `triangleFree_exists_indep_shearer` (line 1355): $\alpha(G) \ge n f(\alpha(G))$ and $\alpha(G)(\alpha(G)+1) \ge n$.
  - `triangleFree_exists_indep_log` (line 1413): for $n \ge 9$, $\alpha(G)^2 \ge n(\frac{1}{2}\ln n - \frac{3}{2})$.
  - `h3_quad_lower` (line 1459): $h_3(k) \ge k^2 / 16$ for all $k \in \mathbb{N}$ by telescoping $\sqrt{h_3(j+1)} - \sqrt{h_3(j)} \ge 1/4$.
  - `h3_quarter_lower` (line 1523): $\forall \varepsilon > 0, \forall^\infty k, (1/4 - \varepsilon) k^2 \log k \le h_3(k)$ by telescoping $\sqrt{h_3(j+1)} - \sqrt{h_3(j)} \ge \frac{1-\delta}{2}\sqrt{\log k}$ over $j \in [\lceil \delta k \rceil, k)$.
  - `erdos_1013_graver_yackel` (line 1693): immediate corollary matching the exact upstream type `Erdos1013.erdos_1013.variants.graver_yackel`.

## 4. Honest Open Wall

`WALL:` Improving our unconditional Lean 4 asymptotic constant from $1/4$ to $1/2$ (`erdos_1013.variants.lower`) requires formalizing Molloy's entropy-compression / Davies–Illingworth hard-core occupancy coloring theorem ($\chi(G) \le (2+o(1))\sqrt{n/\log n}$). Closing the open conjecture `erdos_1013.parts.i` (determining the exact constant in $[1/2, 2]$) and `erdos_1013.parts.ii` ($h_3(k+1)/h_3(k) \to 1$) remains completely open in the mathematical literature.
