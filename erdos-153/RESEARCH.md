# Gate 3 AND-OR Research Blueprint & Barrier Diagnosis — Erdős Problem #153

**Target:** Erdős Problem #153 (`[ESS94]`, Problem 2, p. 345)  
**Claim Status:** `partial` — **both branches are now Lean-verified** (0 errors, 0 `sorry`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`; `verify/lean_report.json`, `verify/upstream_bridge_report.json`). Honest Decline on full `#153` with the `WALL:` diagnosis of §1. Headline: first kernel-verified universal lower bound for #153, `∀ n ≥ 10^32, ∀ Sidon A, |A| = n ⇒ Q(A) ≥ 25`, hence `liminf f(n) ≥ 25` — stated for the exact upstream constant `Erdos153.f`.

**Attribution (checked live 2026-12-31, see `LITERATURE.md` §2):** *no mathematical ingredient here is claimed as new.* The clipped-gap Cauchy–Schwarz (Nodes 1.1–1.2) and the sliding-window `L²` identity (Node 2.2) are itsfinidi's Lemmas 2.1–2.2; the dyadic two-endpoint consequences (Nodes 1.3–1.4) are an any-diameter, Lean-formalized generalization of itsfinidi's Theorem 3; the 4-site lag correlation (Node 2.3) is Tsoukalas et al.'s device (proof of #152); the Schur-test combination (Nodes 2.4–2.5) is Prieto's method with a coarser 32-bin kernel. The certified constant `25.04` is *weaker* than the prose bounds `30.14` (Prieto, referee-verified) and `30.58` (mrm-vdb). The contribution is the fully machine-checked proof, the explicit finite-`n` threshold, and the kernel-verified certificate.

---

## 1. Honest Wall Diagnosis for Full Erdős #153 (`WALL:`)

Let $A \subset \mathbb{N}$ be a finite Sidon set of size $n$ and $A + A = \{s_0 < s_1 < \dots < s_{t-1}\}$ ($t = \binom{n+1}{2}$), with
$$Q(A) := \frac{1}{t}\sum_{r=1}^{t-1} (s_r - s_{r-1})^2, \qquad f(n) := \inf_{\substack{A \subset \mathbb{N},\ |A| = n \\ A \text{ Sidon}}} Q(A).$$

**`WALL:` Full divergence ($f(n) \to \infty$) vs bounded counterexample ($f(n) = O(1)$) reduces to the discrete realizability of two-ended cusp profiles:**
1. **Cyclic & interior barrier (Gate 2 verified, matching `RUZSA-CYCLIC-SIDON.md`):** On $\mathbb{Z}/M\mathbb{Z}$, Ruzsa Sidon sets have cyclic mean squared gap converging to $6.000$ (for $p = 17 \to 1009$); on the integer interior $[0.2D, 1.8D]$, their gap cost stays bounded ($\approx 23.2$). Thus no purely local/interior statistic can force $Q(A) \to \infty$.
2. **Continuous & 4-point correlation barrier (`PROFILES.md`, `CORRELATION-BARRIER.md` + Gate 2 multi-$H$ check):** Under bounded $Q(A_n) \le B$, rescaled measures $\mu_n = n^{-1}\sum_{a \in A_n} \delta_{a/n^2}$ have subsequential $L^2$ weak limits $f$ on $[0, \kappa]$ with $\int f = 1$, $\|f\|_2^2 \le 1$, and $Q \ge 4 \int_0^{2\kappa} \frac{ds}{(f*f)(s)}$. The two-ended cusp $f(u) \propto [u(\kappa - u)]^{-1/4}$ satisfies $\|f\|_2^2 \le 1$ AND $\int_0^{2\kappa} \frac{ds}{(f*f)(s)} < \infty$. Furthermore, our Gate 2 multi-window optimization confirms that global $H$-site 4-point correlation ($H = 2, \dots, 9$) saturates near $Q \approx 30.3$ on this cusp (with localized endpoint 4-point correlations adding $< 0.03$), consistent with `CORRELATION-BARRIER.md`.
3. **Fourier $L^2$ non-obstruction (Gate 2 calculation):** For any partition $A = B \cup C$ with $B \subset [0, \varepsilon \kappa n^2]$ ($|B| = \alpha n$) and bulk $C$ ($|C| = \beta n$), Sidonicity gives $\int_0^1 |\widehat{1_B}(\theta)|^2 |\widehat{1_C}(\theta)|^2 \, d\theta = |B||C| = \alpha\beta n^2$. The major arc $|\theta| \le (4\varepsilon\kappa n^2)^{-1}$ contributes $\Theta(\alpha^2 \beta^2 n^2 / \kappa) \le \alpha\beta n^2$, so the $L^2$ Fourier orthogonality identity does not forbid endpoint cusps.
4. **Disproof barrier (`DELETION-BARRIER.md` + Gate 2 experiments):** Random cusp hosts of multiplicity $O(\log N / \log\log N)$ (`GENUINE-SUMSET-RELAXATION.md`) contain no $B_2[g]$ subset of size $\varepsilon\sqrt{N}$ (Saxton–Thomason containers). Our Gate 2 C++20 experiment (`experiments/probe_cusp.cpp`) shows dense endpoint clusters ($f_{\text{avg}} \approx 3.3$) extend greedily at finite $n \le 320$, but greedy completion dies once $n \gg \kappa \log n$ because $|A + A - A| \sim n^3 / 2 \gg D$. All known algebraic constructions (Singer, Bose–Chowla, Ruzsa, Erdős–Turán, Davis 3-polynomial) have bounded limiting density and hence $Q(A) = \Omega(\log n)$.

Resolving full `#153` therefore requires a genuinely new additive-combinatorial principle distinguishing true finite Sidon sets from both 4-point correlation models and $O(\log N / \log\log N)$-multiplicity sumsets (either forbidding two-ended cusps or constructing a coordinated algebraic multi-scale cusp).

---

## 2. AND-OR Proof Blueprint of Our Results (All Mechanically Verified in Lean 4)

We prove **two interlocking finite-$n$ theorem families** directly for the exact upstream definition `Erdos153.f` / `Q(A)` (verbatim copy + `f_eq_upstream`, Section 6 of `lean/Erdos153.lean`), using **zero weak limits, zero measure theory, and zero compactness** — pure elementary finite sums in Lean 4:

### Branch 1: Exact Finite-$n$ Two-Endpoint Shell Inequality & Quantitative Divergence Theorems [Lean formalization of itsfinidi's Lemma 2.1 / Theorem 3, generalized to any diameter]
- **Node 1.1 (`gap_overlap_sum`) — `(a) elementary-rigorous`:**
  For any strictly increasing sequence $0 = s_0 < s_1 < \dots < s_{t-1} = 2D$ and any interval $[u, v] \subseteq [0, 2D]$, defining $\ell_r(u, v) := \max(0, \min(s_r, v) - \max(s_{r-1}, u))$ satisfies $\sum_{r=1}^{t-1} \ell_r(u, v) = v - u$ (exact telescoping via $c_r := \min(\max(s_r, u), v)$).
- **Node 1.2 (`interval_gap_sq_lower`) — `(a) elementary-rigorous`:**
  At most $|S \cap (u, v)| + 1$ indices $r$ satisfy $\ell_r(u, v) > 0$. By Cauchy–Schwarz, $\sum_{r=1}^{t-1} \ell_r(u, v)^2 \ge \frac{(v - u)^2}{|S \cap (u, v)| + 1}$.
- **Node 1.3 (`two_endpoint_shell_bound`) — `(a) elementary-rigorous`:**
  For any strictly increasing $0 = x_0 < x_1 < \dots < x_K \le D$, the $2K$ intervals $[x_{k-1}, x_k] \subset [0, D]$ and $[2D - x_k, 2D - x_{k-1}] \subset [D, 2D]$ are pairwise interior-disjoint. Bounding $|S \cap (x_{k-1}, x_k)| \le \binom{N_L(x_k)+1}{2}$ and $|S \cap (2D-x_k, 2D-x_{k-1})| \le \binom{N_R(x_k)+1}{2}$ gives the exact zero-error-term inequality:
  $$\sum_{r=1}^{t-1} (s_r - s_{r-1})^2 \;\ge\; \sum_{k=1}^{K} \left( \frac{(x_k - x_{k-1})^2}{\binom{N_L(x_k)+1}{2} + 1} + \frac{(x_k - x_{k-1})^2}{\binom{N_R(x_k)+1}{2} + 1} \right).$$
- **Node 1.4 (`dyadic_endpoint_divergence`) — `(a) elementary-rigorous`:**
  Specializing to dyadic scales $x_j = 2^{-j} D$ ($0 \le j \le K$, $2^K \le n$) yields:
  $$Q(A) \;\ge\; \frac{D^2}{4 \, t \, n^2} \sum_{j=0}^{K-1} \left(\frac{1}{\rho_L(A; j)^2 + 2} + \frac{1}{\rho_R(A; j)^2 + 2}\right), \qquad \rho_L(A; j) := \frac{N_L(2^{-j} D)}{2^{-j} n}.$$
  Consequences (all proved in Lean 4):
  1. **Sharp $\Omega(\log n / M^2)$ lower bound at arbitrary diameter $D$:** Whenever $\rho_L(A; j) \le M$ (or $\rho_R(A; j) \le M$) for $0 \le j < K$, $Q(A) \ge \frac{D^2}{4 t n^2} \cdot \frac{K}{M^2 + 2}$ (with $D \ge \binom{n}{2}$, this gives $\Omega(\log n / M^2)$ for all $D$, matching C. Davis's $O(\log n)$ upper bound up to constants and strictly generalizing minimal-diameter divergence to all diameters!).
  2. **Super-logarithmic divergence beyond $L^\infty$:** Whenever $\rho_L(A; j) \le M \sqrt{j + 1}$ (or $\rho_R$), $Q(A) \ge \frac{c_0}{M^2 + 2} H_K = \Omega(\log\log n) \to \infty$.
  3. **Simultaneous dual-cusp necessary condition:** Any bounded-$Q$ family $Q(A_n) \le B$ must have both harmonic sums $\sum_{j=0}^{\lfloor \log_2 n \rfloor} (\rho_{L/R}(A_n; j)^2 + 2)^{-1} \le O(B)$ bounded simultaneously.

### Branch 2 [STATUS: **VERIFIED IN LEAN 4** — `erdos_153_universal_ge_25_explicit`, `erdos_153_universal_ge_25` in `lean/Erdos153.lean`; kernel axiom audit clean]: Universal Lower Bound `∀ᶠ n in atTop, 25 ≤ Erdos153.f n` [finite-$n$ proof, method of Prieto with a 32-bin kernel]
- **Node 2.1 (`sidon_card_add`, `cauchy_schwarz_diam`) — `(a) elementary-rigorous`:**
  $|A + A| = n(n+1)/2$, $D \ge n(n-1)/2$, and $Q(A) \ge \frac{4 D^2}{t(t-1)}$. In particular, if $D \ge 2 n^2$ ($\kappa \ge 2$), then $Q(A) \ge \frac{64 n^2}{(n+1)^2} \ge 25$ for all $n \ge 2$.
- **Node 2.2 (`sliding_window_l2_sidon`) — `(a) elementary-rigorous`:**
  For any integer $L \ge 1$ and $A_0 \subset [0, D]$ Sidon, $w_j := |\{a \in A_0 : a \le j < a + L\}|$ satisfies $\sum_{j=0}^{D+L-1} w_j^2 \le L^2 + n L$.
  Partitioning $[0, D]$ into $M = 32$ equal bins $\beta(a) = \min(31, \lfloor 32 a / D \rfloor)$ with $c_i = |\{a : \beta(a) = i\}| / n$ and choosing $L = n \lfloor \sqrt{n} \rfloor$ yields the explicit finite-$n$ discrete $L^2$ bound (with zero measure theory):
  $$32 \sum_{i=0}^{31} c_i^2 \;\le\; \kappa + O(n^{-1/4}) \qquad (\kappa = D / n^2 < 2).$$
- **Node 2.3 (`four_site_correlation_finite`) — `(a) elementary-rigorous`:**
  For $h \in \{1, 2, 3\}$, $P_E(h) \le 4 P_S(h)$, hence $\sum_{r=1}^{t-1} e_4(d_r) \ge 2 \sum_{h=1}^3 (4 - h) P_S(h) \ge \frac{1}{4} \sum_{u \in \mathbb{Z}} Y_u (Y_u - 1) \ge \frac{1}{2} \sum_{\ell=1}^3 \sum_{|u| \le R_\ell} (Y_u - \ell)$, yielding
  $$\frac{1}{t} \sum_{r=1}^{t-1} e_4(d_r) \;\ge\; \frac{n}{n+1} \sum_{i,j=0}^{31} B_{i,j} c_i c_j - \frac{2 \kappa}{32} \frac{n}{n+1} (27 + 2\cdot 13 + 3\cdot 4) - O(n^{-1}).$$
- **Node 2.4 (`step_dual_gap_bound`) — `(a) elementary-rigorous`:**
  Using the symmetric nonincreasing $M = 32$ step function $H_p = h_p / 10 \ge 9/2$ (`schur_cert_32.json`), $K_p = 2 j_p H_p - j_p^2$, and the exact pointwise inequality $d^2 \ge 2 H_p d - K_p + e_4(d)$ evaluated at left endpoints on $[0, D]$, right endpoints on $[D, 2D]$, and $\arg\max$ on the at-most-one straddling gap:
  $$\frac{n+1}{n} Q(A) \;\ge\; R \kappa - \sum_{i,j=0}^{31} (K_{p(i,j)} - B_{i,j}) c_i c_j - O(n^{-1}).$$
- **Node 2.5 (`cert_schur_rows_raw`, `cert_schur_rows`, `schur_amgm_32`) — `(a) elementary-rigorous` (verified by the Lean kernel via `decide`, zero `native_decide`):**
  With the exact integer tables $(h_0,\dots,h_{31}) = $ `H_num`, $(j_0,\dots,j_{31}) = $ `j_int`, $(W_0,\dots,W_{31}) = $ `W_int` (`experiments/schur_cert_32.json`, re-parsed from the Lean source by `verify/check.py`), $K_{10}(p) = 2 j_p H_p - 10 j_p^2$, $B_{ij} = 4\,[|i-j|\le 26] + 4\,[|i-j|\le 12] + 4\,[|i-j|\le 3]$, $M_{ij} = 10\,K_{10}(p(i,j)) + 2504 - 100\,B_{ij}$ and $R = $ `R_32_100` $= 146200 = 3200 \cdot \tfrac{731}{16}$:
  $$\sum_{j=0}^{31} M_{ij}\,W_j \;\le\; R\,W_i \qquad \forall i \in \operatorname{Fin} 32 \quad(\text{min slack } 11600).$$
  By AM–GM ($2 c_i c_j \le c_i^2 W_j / W_i + c_j^2 W_i / W_j$) and Node 2.2 (`bin_l2_bound_32`: $32\sum c_i^2 \le D/n^2 + 600\,n^{-1/4}$ for $n \ge 10^4$, $D < 2n^2$), combined with the Step-A lower bound `hH_lower` $\sum_r 2H_{m(r)}d_r \ge \tfrac{4D}{32}\sum_p H_p$ and the exact identity `hR_eq_r` $\tfrac{4}{32}\sum_p H_p - \tfrac{130}{64} = \tfrac12\cdot\tfrac{731}{16}$ (which cancels the $\tfrac{R}{3200}\tfrac{D}{n^2}$ contribution of `schur_amgm_32` to the digit), one obtains `hgap_main`:
  $$\frac{n+1}{n}\,Q(A) \;\ge\; 25.04 - \frac{R}{3200}\cdot\frac{600}{n^{1/4}} - \frac{2\big((n+2)\,K_0 + 6n + 50\big)}{n^2}, \qquad R/3200 = 731/16,\; K_0 = K_{10}(0)/10 = 436.8.$$
  For $n \ge 10^{32}$ the two error terms are $\le 1/100$ each (`herr1`, `herr2`), so $Q(A) \ge \tfrac{2502}{100}\tfrac{n}{n+1} \ge 25$ (`h2502`, `hgap_ge`).
- **Node 2.6 (`Q_ge_25_of_small_diam`, `erdos_153_universal_ge_25_explicit`, `erdos_153_universal_ge_25`, `f_eq_upstream`, `erdos_153_upstream_universal_ge_25`) — `(a) elementary-rigorous`:**
  Shift to $0 \in A_0$, split on $D \ge 2n^2$ (Node 2.1 gives $25$ directly) or $D < 2n^2$ (Node 2.5). Every Sidon set with $|A| \ge 10^{32}$ satisfies $Q(A) \ge 25$; since `exists_sidon_of_card` makes the infimum non-empty, $\forall^{\infty} n,\ 25 \le f(n)$. Section 6 proves the verbatim upstream body equals `Q` (`Q_eq_upstream_body`, real vs. natural subtraction agree because the enumeration is strictly increasing) and `Erdos153Upstream.f = f`; `lean/UPSTREAM_BRIDGE_153.lean` checks by `rfl` against the *genuine* imported upstream module that `Erdos153Upstream.f = Erdos153.f`.

---

## 3. Verification Record & Epistemic Summary

| Artifact | Status (2026-12-31) |
|---|---|
| `lean/Erdos153.lean` (3675 lines, Sections 1–6) | `tools/check_lean.sh`: **accepted**, 0 errors, 0 `sorry`, no `native_decide`/`axiom`/`unsafe`; `#print axioms erdos_153_all_headline` = `[propext, Classical.choice, Quot.sound]` (`verify/lean_report.json`) |
| `lean/UPSTREAM_BRIDGE_153.lean` | imports the real `FormalConjectures.ErdosProblems.153`; `Erdos153Upstream.f = Erdos153.f := rfl` **accepted** (`verify/upstream_bridge_report.json`) |
| `verify/check.py` | **accepted**: tables parsed *from the Lean source*, exact `Fraction` re-verification of all `cert_*` inequalities + `pointwise_gap_quad` ($d \le 400$); distinct-method cross-check `λ_max(M)/R = 0.99902` (power iteration); exact replay of the final chain at $n = 10^{32}$; 8 negative controls (corrupted `j`, zero weight, $R\pm$, infeasible $C=26$, non-Sidon, threshold $10^{16}$, wrong 4th root) all rejected; hypothesis-free identities on 11 concrete Sidon sets (`verify/report.json`) |

- Every node (1.1–1.4, 2.1–2.6) is **(a) elementary-rigorous** — zero external theorems beyond standard Mathlib algebra/order/finsets, zero weak limits, zero measure theory, zero compactness.
- Every numerical certificate entry is checked by the Lean 4 kernel (`decide`) **and** by an independent stdlib Python verifier with positive and negative controls, the latter re-reading the tables from the Lean text.
- The `WALL:` diagnosis of §1 is *not* a theorem: it is a documented barrier analysis (Gate 2 experiments + the prose barriers of Davis–Codex) explaining why full `#153` is out of reach for these methods.
- Novelty: **formal verification only.** No new constant, no new mathematical idea is claimed (see the Attribution line above).
