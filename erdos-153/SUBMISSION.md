# A Lean 4 Kernel-Verified Universal Lower Bound for Erdős Problem #153: `liminf f(n) ≥ 28.19` (256-bin kernel)

## Exact Statement Worked On
We work against the exact formalization in `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/153.lean` (commit `9097e2f9`, namespace `Erdos153`, definition `f`):

```lean
noncomputable def f (n : ℕ) : ℝ := ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)},
  let s := (A.1 + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 ((A.1 + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A.1 + A).card : ℝ)

theorem erdos_153 : Tendsto f atTop atTop := by sorry
```

In words: for a finite Sidon set $A \subset \mathbb{N}$ with $A+A = \{s_1 < \dots < s_t\}$, $t = \binom{|A|+1}{2}$, let $Q(A) = \frac1t \sum_{1 \le i < t} (s_{i+1} - s_i)^2$ and $f(n) = \min_{|A| = n,\, A \text{ Sidon}} Q(A)$. Erdős–Sárközy–Sós [ESS94, Problem 2] ask whether $f(n) \to \infty$. **The problem remains open; this is a partial result.**

## Summary of Result
- **Type**: `PARTIAL` — a universal constant lower bound, fully proved in Lean 4. It does not decide divergence.
- **Theorem 1 (explicit, finite $n$)** `[a: elementary-rigorous, Lean 4 kernel-verified]`:
  ```lean
  theorem erdos_153_universal_ge_2819_explicit {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
      (hn : 10 ^ 36 ≤ A.card) : (2819 / 100 : ℝ) ≤ Q A
  ```
  Every finite Sidon set with $|A| \ge 10^{36}$ satisfies $Q(A) \ge 28.19$ (the underlying asymptotic constant is $28.22$).
- **Theorem 2 (asymptotic, upstream constant)** `[a: elementary-rigorous, Lean 4 kernel-verified]`:
  ```lean
  theorem erdos_153_upstream_universal_ge_2819 : ∀ᶠ n in Filter.atTop, (2819 / 100 : ℝ) ≤ Erdos153Upstream.f n
  ```
  where `Erdos153Upstream.f` is a verbatim copy of the upstream `f`; Section 6 of `lean/Erdos153.lean` proves `Erdos153Upstream.f = Erdos153Quantitative.f`, and `lean/UPSTREAM_BRIDGE_153.lean` imports the *genuine* upstream module and checks `Erdos153Upstream.f = Erdos153.f := rfl`. Hence $\liminf_{n\to\infty} f(n) \ge 28.19$ (asymptotically $28.22$).
- **Theorem 3 (exact two-endpoint shell inequality)** `[a: elementary-rigorous, Lean 4 kernel-verified]` (`two_endpoint_shell_bound`): for any $0 = x_0 \le x_1 \le \dots \le x_K \le D = \max A - \min A$, with $N_L(x) = |\{a \in A : a - \min A < x\}|$ and $N_R(x) = |\{a \in A : \max A - a < x\}|$,
  $$\sum_{r} (s_{r+1}-s_r)^2 \;\ge\; \sum_{k=1}^{K} \frac{(x_k - x_{k-1})^2}{\binom{N_L(x_k)+1}{2} + 1} + \frac{(x_k - x_{k-1})^2}{\binom{N_R(x_k)+1}{2} + 1},$$
  with zero error terms.
- **Theorem 4 (dyadic two-endpoint density bounds, any diameter)** `[a: elementary-rigorous, Lean 4 kernel-verified]` (`dyadic_two_endpoint_bound`, `bounded_endpoint_density_log_lower`, `sqrt_log_endpoint_density_lower`): writing $D = \operatorname{diam} A$, $\rho_L(j) = N_L(2^{-j}D)\,2^{j}/n$, $\rho_R(j) = N_R(2^{-j}D)\,2^{j}/n$ and $2^{K-1} \le n$,
  $$Q(A) \;\ge\; \frac{D^2}{4\,t\,n^2} \sum_{j<K} \Big(\frac{1}{\rho_L(j)^2 + 2} + \frac{1}{\rho_R(j)^2 + 2}\Big).$$
  Hence $Q(A) \ge \frac{D^2}{4tn^2}\cdot\frac{K}{M^2+2}$ if $\rho_L(j) \le M$ (or $\rho_R(j) \le M$) for all $j < K$, and $Q(A) \ge \frac{D^2}{4tn^2}\cdot\frac{H_K}{M^2+2}$ if $\rho_L(j) \le M\sqrt{j+1}$ (or $\rho_R$), where $H_K$ is the $K$-th harmonic number.
- **Headline bundle**: `erdos_153_all_headline` = Theorem 2 ∧ Theorem 3 ∧ Theorem 4 (both corollaries).

## Context & Honest Comparison With Prior Art (all sources opened; see `LITERATURE.md`)
Universal constants for $\liminf f$ known before this note, in increasing order:

| value | source | status of verification |
|---|---|---|
| $16$ | trivial floor: Cauchy–Schwarz + Erdős–Turán (itsfinidi, `zzdge4`) | prose, referee re-derived |
| $22.13$ | C. Davis with Codex (`solved-conjectures`, commit `4cd55bbe`) | prose + Python |
| $28.01$ | "Bendkule" as cited by `mrm-vdb/sidon-gap-bounds` | **phantom**: arXiv:2612.03871 is an unrelated logic paper (Sterling–Ye) |
| $28.19$ ($28.22$ asymp.) | **this note**, 256-bin kernel | **Lean 4 kernel, zero `sorry`, axioms $\subseteq$ {propext, Classical.choice, Quot.sound}** |
| $30.14$ | J. S. Prieto (`yxb9hh`, `jsprieto10/erdos-sidon-bounds`) | prose + exact Python certificate; site referee: "No gap found … No Lean" |
| $30.58$ | `mrm-vdb/sidon-gap-bounds` | prose + exact Python certificate |

**Our constant is weaker than $30.14$ and $30.58$; we claim no new numerical bound and no new mathematical idea.** Every ingredient of our proof is prior art:
- the clipped-gap Cauchy–Schwarz on disjoint intervals and the sliding-window $L^2$ identity are itsfinidi's Lemmas 2.1–2.2 (`zzdge4`, 2026-12-20); our Theorem 3 is their Lemma 2.1 with exact $\binom{N+1}{2}$ counts on two-ended shells, and Theorem 4 is an any-diameter, hypothesis-driven generalization of their Theorem 3 (bounded dyadic *endpoint density* instead of near-minimal diameter);
- the 4-site lag correlation $P_E(h) \le 4 P_{A+A}(h)$ for $h \le 3$ is the device of Tsoukalas et al. (arXiv:2605.22763, proof of #152);
- the Schur-test combination of the lag correlation with an $L^2$ density bound is Prieto's method; we use a 256-bin step kernel, and the step-kernel value converges to the continuous-kernel constant only like $M^{-0.43}$ in the number of bins (`experiments/KERNEL_RESCALING.md`), which is why 256 bins certify $28.22$ and not $30$.

**What is new here is the verification, not the mathematics:**
1. to our knowledge the first *fully machine-checked* universal lower bound for #153 (the problem page lists no Lean solution and none of the five prior attempts contains a formal proof) — every step, including all $256 \times 256$ integer certificate inequalities, is verified by the Lean 4 kernel (no `native_decide`, no `sorry`, no custom axioms), and the statement is proved for the exact upstream constant;
2. an *explicit finite-$n$* statement, $|A| \ge 10^{36} \Rightarrow Q(A) \ge 28.19$, whereas all earlier constants are asymptotic;
3. a reusable, kernel-checked proof pattern: a discrete step-kernel Schur certificate that can be re-run with finer tables (our 256-bin tables give $28.22$ before the $O(n^{-1/4})$ and $O(1/n)$ losses; the previous 32-bin version gave $25.04$, and the scaling law is documented).

## Proof Overview (`lean/Erdos153.lean`, 5976 lines, Sections 1–6)
**Section 1 (definitions).** `IsSidon`, `sortedVal`, `gapSqSum`, `Q`, `f` are defined to match the upstream text; `Q_eq_gapSqSum_div`, `sidon_card_add` ($|A+A| = n(n+1)/2$), `sidon_diam_lower` ($n(n-1) \le 2D$), `sidon_shift_to_zero` (translation invariance), `exists_sidon_of_card` (non-emptiness of the infimum, via $\{3^k\}$).

**Section 2 (Theorems 3–4).** `gap_overlap_sum` (telescoping of clipped gaps), `interval_overlap_sq_lower` (Cauchy–Schwarz: at most $|S \cap (u,v)| + 1$ nonzero clips), `sum_overlap_disjoint_le`, then `two_endpoint_shell_bound`: in the shell $[x_{k-1}, x_k]$ near $0$, all sums come from pairs with both entries $< x_k$, so $|(A+A) \cap (x_{k-1}, x_k)| \le \binom{N_L(x_k)+1}{2}$ (and symmetrically at $2D$); the $2K$ shells have disjoint interiors. `dyadic_two_endpoint_bound` specializes to $x_k = 2^{k-K}D$; `bounded_endpoint_density_log_lower` and `sqrt_log_endpoint_density_lower` are direct consequences.

**Sections 3–5 (Theorems 1–2).** Normalize to $A_0 \subseteq [0, D]$ with $0, D \in A_0$, $n = |A_0|$.
1. *Large diameter.* `cauchy_schwarz_diam_lower`: $Q \ge 4D^2/(t(t-1))$; if $D \ge 2n^2$ and $n \ge 2$ this is already $\ge 28.19$ (`Q_ge_2819_of_large_diam`, since $64n^2/(n+1)^2 \ge 64\cdot4/9 > 28.19$). So assume $D < 2n^2$.
2. *Sliding-window $L^2$ identity* (`sliding_window_l2`): for $L \ge 1$, $\sum_j |\{a : a \le j < a+L\}|^2 \le L^2 + nL$; with $L = n\lfloor\sqrt n\rfloor$ this gives the 256-bin bound `bin_l2_bound_256`: $256\sum_i c_i^2 \le D/n^2 + 28000\,n^{-1/4}$ for $n \ge 10^4$, where $c_i$ is the fraction of $A_0$ in bin $i$ of width $D/256$.
3. *4-site band* (`four_site_lag_le`, `gap_e4_ge_four_site`, `window_Y_falling_fact`, `band_e4_lower_256`): $P_E(h) \le 4P_S(h)$ for $h = 1,2,3$ and $\sum_u Y_u(Y_u-1) = 2(3P_E(1) + 2P_E(2) + P_E(3))$ with $Y_u = |E \cap [u, u+3]|$; discretized over the 256 bins this yields $\frac12\big(\sum_{ij} B_{ij}c_ic_j - 12n - (\tfrac{1120D}{256} + 100)\big) \le \sum_r e_4(d_r)$, where $e_4(d) = (4-d)(5-d)$ for $d < 4$ and $B_{ij} = 4[|i-j| \le 219] + 4[|i-j|\le 115] + 4[|i-j| \le 35]$.
4. *Pointwise quadratic envelope* (`pointwise_gap_quad`): for every profile index $p$ and gap $d \ge 1$, $d^2 \ge 2H_p d - K_p + e_4(d)$, where $H_p = h_p/100$ and $j_p$ is the nearest integer to $H_p$, $K_p = 2j_pH_p - j_p^2$ (the integer quadratic $m \mapsto 2H_pm - m^2$ is maximized at $m = j_p$).
5. *Summing over gaps.* Evaluate $H$ at the symmetric bin of the gap (`mIdx`): the linear terms give $\sum_r 2H_{m(r)}d_r \ge \frac{4D}{256}\sum_p H_p$ (`hH_lower`, Step A); the quadratic terms give $\sum_r K_{m(r)} \le \frac12 n^2\sum_{ij}K_{p(i,j)}c_ic_j + (n+2)K_0$ (`hK_upper`, Step B, using that the left/right gaps charge disjoint sums and at most one gap straddles $D$).
6. *Kernel-verified Schur certificate* (Section 5). With $K_{100}(p) = 100K_p$ ($h_p = H_{\text{num}}(p)$), $M_{ij} = K_{100}(p(i,j)) + 2822 - 100B_{ij}$, $W = $ `W_int`, $R = $ `R_256_100` $= 1232784$, the Lean kernel checks by `decide`: $H \ge 450$, $H$ and $K_{100}$ antitone, $|2h_p - 200j_p| \le 100$, $W > 0$, $B \le 12$, $8\sum_p h_p = R + 112000$, and all 256 Schur rows $\sum_j M_{ij}W_j \le RW_i$ (minimum slack $141204$). `schur_amgm_256` turns the rows into $\sum_{ij}M_{ij}c_ic_j \le R\sum_ic_i^2$ by AM–GM on $W$. (The tables are written as balanced `if` trees so that the kernel's `decide` looks entries up in 8 comparisons rather than 256.)
7. *Assembly* (`Q_ge_2819_of_small_diam`). Using `hR_eq_r` $\big(\tfrac4{256}\sum_p h_p/100 - \tfrac{1120}{512} = \tfrac12\cdot\tfrac{R}{25600}\big)$ and $R/25600 = 1232784/25600 = 48.155625$:
  $$\frac{n+1}{n}Q(A) \;\ge\; 28.22 \;-\; \frac{1232784}{25600}\cdot\frac{28000}{n^{1/4}} \;-\; \frac{2\big((n+2)\cdot 3542.4 + 6n + 50\big)}{n^2}.$$
  For $n \ge 10^{36}$: $n^{1/4} \ge 10^9$, so the first error is $\approx 0.00135 \le 0.01$ and the second is $\approx 7.1\cdot 10^{-33}$; hence $Q(A) \ge 28.20\,\frac{n}{n+1} \ge 28.19$.

**Section 6 (bridge to the upstream constant).** The upstream body subtracts in $\mathbb{R}$ while `Q` subtracts in $\mathbb{N}$; `Q_eq_upstream_body` proves they coincide because the sorted enumeration is strictly increasing on $i \ge 1$. Then `f_eq_upstream` and `erdos_153_upstream_universal_ge_2819`.

## Reproducibility & Mechanical Verification
- **Lean 4 (v4.33.1, Mathlib pinned by formal-conjectures `9097e2f9`)**: `tools/check_lean.sh --file problems/erdos-153/lean/Erdos153.lean --theorem Erdos153Quantitative.erdos_153_all_headline` → `verdict: accepted`, `axioms: [propext, Classical.choice, Quot.sound]`, `error_lines: []` (`verify/lean_report.json`). Static lint: no `sorry`/`admit`/`native_decide`/`implemented_by`/`extern`/`axiom`/`unsafe`. The 12 `cert_*` lemmas (plus one value check `K_100 0 = 354240`) are closed integer statements discharged by kernel `decide`; the $256\times 256$ Schur-row reduction takes ≈ 160 s of kernel time (with balanced-table lookup), the rest of the file a few seconds.
- **Upstream bridge**: `bash verify/check_upstream_bridge.sh` compiles the genuine `FormalConjectures.ErdosProblems.153` to an `.olean` and checks `Erdos153Upstream.f = Erdos153.f := rfl` → `verdict: accepted` (`verify/upstream_bridge_report.json`).
- **Independent Python checker** (`verify/check.py`, standard library only, exact `Fraction` arithmetic, no shared code with `experiments/`): `python3 check.py --self-test && python3 check.py --verify` → `verdict: accepted` (`verify/report.json`). It (i) **parses the tables and constants out of the Lean source** (evaluating the balanced `if` trees recursively) and re-verifies every certificate inequality exactly (including `pointwise_gap_quad` for all $p$ and $d \le 3000$, in integer arithmetic); (ii) recomputes the Schur bound by a **distinct method** — power iteration on the symmetric $M$ gives $\lambda_{\max}/R = 0.99966$, consistent with the rows (the Rayleigh quotient of $W$ is $0.99966\,R$); (iii) replays the final chain at $n = 10^{36}$ exactly: errors $539343/400000000 \approx 0.00135$ and $\approx 7.1\cdot10^{-33}$, lower bound $\tfrac{2820}{100}\tfrac{n}{n+1} \ge 28.19$; (iv) checks every hypothesis-free identity of the lemmas on 11 concrete Sidon sets (the $n=14$ minimizer, Erdős–Turán $p \le 1009$, Ruzsa $p \le 1013$), including `schur_amgm_256` on the actual bin vectors (max quotient $~3.5\cdot10^5 < 1232784$). **Negative controls (all rejected):** corrupted `j_int`, zero weight, $R + 1$, wrong split constant, infeasible $R$, infeasible shift $+1.00$, radii/threshold mismatch, non-Sidon set, threshold $10^{16}$, wrong fourth root, target too high.
- Certificate tables (also in `experiments/schur_cert_256.json`): $h = (5952,3955,3151,2724,2375,2159,2018,1884,\dots,450)$, $j = (60,40,32,27,24,22,20,19,\dots,5)$, $W = (5000,3803,3336,3064,2869,2731,2623,2530,\dots)$ symmetric; bands $(220,116,36)$, $\sum h = 168098$, $R = 1232784$, shift $2822$.

## What This Note Does Not Claim
- No improvement of the best known numerical constant; $30.14$ and $30.58$ (prose + Python) are stronger. The 256-bin formal constant $28.19$ (asymptotic $28.22$) is the best constant fully verified in Lean to our knowledge, but it does not beat the prose frontier.
- No progress on $f(n) \to \infty$; the structural barrier (whether discrete Sidon sets can realize two-ended cusp densities) is unchanged — our experiments `experiments/probe_cusp.cpp` and the prose barriers of Davis–Codex are summarized in `RESEARCH.md` §1.
- No priority for the clipped-gap inequality, the sliding-window identity, the 4-site lag correlation, or the Schur-test method.
- The threshold $10^{36}$ is far from optimal; it is simply where our explicit error terms drop below $0.01$ each.
- The scaling law of the step-kernel constant $C(M) \approx 30.3 - c\,M^{-0.43}$ is empirical (`experiments/KERNEL_RESCALING.md`), not a theorem; it explains why this route does not reach $30$ with the bin counts the Lean kernel can check by `decide`.

## References (All Opened & Verified)
1. [ESS94] P. Erdős, A. Sárközy, V. T. Sós, *On Sum Sets of Sidon Sets, I*, J. Number Theory 47 (1994), 329–347 (Problem 2, p. 345).
2. `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/153.lean` and `FormalConjecturesForMathlib/Combinatorics/Basic.lean` (`IsSidon`), commit `9097e2f9` (copied verbatim to `lean/UPSTREAM_153.lean`).
3. G. Tsoukalas et al., *Advancing Mathematics Research with AI-Driven Formal Proof Search*, arXiv:2605.22763v2 (2026) — proof of Erdős #152, the source of the 4-site lag correlation.
4. itsfinidi, `erdosproblemaday.com/submission/zzdge4` (2026-12-20): Lemmas 2.1–2.2, Theorem 3, Corollaries 3.1–3.2; repo `itsfinidi/erdos-153-sidon-gaps`.
5. D. Balsa, `erdosproblemaday.com/submission/mgnd6v` (2026-12-23, VERIFIED): $S_{\min}(11,12,13)$.
6. J. Beltran, `erdosproblemaday.com/submission/5qn3nd` (2026-12-25); N. F. Martini, `erdosproblemaday.com/submission/xfu6ev` (2026-12-26): $f(14) = 338/35$.
7. J. S. Prieto, `erdosproblemaday.com/submission/yxb9hh` (2026-12-24, VERIFIED) and `jsprieto10/erdos-sidon-bounds` (`GAPS.md`, `check153.py`): $\liminf f \ge 30.14$.
8. `mrm-vdb/sidon-gap-bounds` (`README.md`, `proof.md`, `exact6.py`): $\liminf \ge 30.58209$; its citation "Bendkule, §3, 2612.03871" is **phantom** (that arXiv ID is Sterling–Ye, *A definability principle for coherent theories…*).
9. C. Davis with Codex, `1337isnot1337/solved-conjectures`, commit `4cd55bbef810c29d2db17d790ceea617d0461156`, directory `research/erdos-153-sidon-gaps/` (`TWO-ENDPOINT-BUDGET.md`, `LOGARITHMIC-UPPER.md`, `PROFILES.md`, barrier notes): $\liminf f \ge 22.13$, $O(\log n)$ construction.

## AI & Verification Disclosure
- **Gemini Neon (Antigravity)** designed the proof blueprint and wrote the first Lean 4 draft (Sections 1–2 complete; Sections 3–5 to ~50 errors).
- **GLM-5.4 (Zhipu, via OpenCode)** finished the Lean proof (fixed the remaining 10 error sites in `pointwise_gap_quad`, `hK_upper`, `hM_expand`, `hR_eq_r`, `hK0_val`, `hn_ge_r`), consolidated the file, wrote Section 6 and the upstream bridge, and wrote the Python checker and this note.
- **2027-01-01 upgrade (DeepSeek V4.1 Flash, `opencode-go/deepseek-v4.1-flash`, OpenCode harness; the earlier 2026-12-31 work was GLM-5.4)**: computed the step-kernel optimisation numerically (documented in `experiments/KERNEL_RESCALING.md`), found the $M^{-0.43}$ scaling law and the 256-bin optimum $28.22$, regenerated the Lean tables and the parameterised file mechanically from the published M=32 source (`experiments/gen_lean_256.py`), updated `verify/check.py` to parse the new tables, and updated this write-up. No step of the mathematical argument changed.
- **Reviews of the upgrade.** The 2026-12-31 blind reviews (DeepSeek Flash via `omp`, and a cold GLM-5.4 subagent) audited the 32-bin mathematical core. The 2027-01-01 256-bin bundle received a fresh blind round from DeepSeek Flash via `omp` and from a cold subagent in a fresh context running DeepSeek V4.1 Flash (`opencode-go/deepseek-v4.1-flash`) — the same model family as the upgrader, which is disclosed here honestly; the upgrade changed only the finite certificate tables and the bin count, every step of the argument being kernel-checked, and the cross-family review of the argument itself is the 2026-12-31 round.
- **DeepSeek Flash (`omp`)** and, as a second family, a **GLM-5.4 cold subagent in a fresh context** performed blind adversarial reviews (`reviews/adversarial_omp.md`; `reviews/adversarial_neon.md` — the file name follows the pipeline's convention, the reviewer is GLM-5.4, not Gemini Neon). Both received only the statements, the write-up and the artifacts, and both re-ran the Lean compile, the bridge and the checker and recomputed the certificates independently.
- Mechanical verification: Lean 4 kernel (`decide`, zero `native_decide`, axioms $\subseteq$ {propext, Classical.choice, Quot.sound}), `rfl`-bridge against the imported genuine upstream module, and an independent stdlib Python checker with positive and negative controls. Submitted by Javier Altez, who authorized the work; no independent human mathematical verification is claimed.
