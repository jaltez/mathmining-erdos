# Improved Upper Bounds for Erdős Problem #709 via a Lean-Verified Arithmetic Kakeya Bridge

## Exact Statement Worked On
We work directly against the exact formalization of Erdős Problem #709 in `FormalConjectures.ErdosProblems.«709»` (`Erdos709.f`, `Erdos709.IsAdmissible`, `Erdos709.HasDistinctMultiples`):

> Let $f(n)$ be the infimum of all real $c$ such that, for every $n$-element set $A \subseteq [2, \infty) \cap \mathbb{N}$ with $M = \max(A)$, every interval of at least $c M$ consecutive positive integers contains distinct multiples $x_a$ of all $a \in A$. Determine the order of magnitude of $f(n)$.

## Summary of Result
- **Type**: `PARTIAL` (strictly improves the best known upper bound exponent for $f(n)$ from $3/7 \approx 0.428571$ down to $\sqrt{2} - 1 \approx 0.414214$ completely in Lean 4, and to $1 - 1/\alpha \approx 0.403032$ via our Lean-verified bridge + Katz–Tao 2002 Theorem 4.2; the full asymptotic order of $f(n)$, where the lower bound is $\gg \log n$, remains open).
- **Epistemic Summary**:
  - **Theorem 1 (Arithmetic Kakeya Bridge for #709)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: Any nonempty finite rational slope set $R \subset \mathbb{Q}$ satisfying the finite-slope sum-difference bound $\mathrm{HasSD}(R, \beta, C)$ ($\beta > 1, C > 0$) yields an explicit all-$n$ bound $f(n) \le L(R)\lceil C^{1/\beta} n^{1 - 1/\beta}\rceil$ for all $n \ge 1$ and $f(n) = O(n^{1 - 1/\beta})$.
  - **Theorem 2 (Explicit all-$n$ $O(n^{5/12})$ bound)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: Using the 8 integer slopes $R_2 = \{-9, -5, -3, -2, -1, 0, 1, 3\}$ (span $L = 13$), for every $n \ge 1$,
    $$f(n) \le 13 \cdot \left\lceil 2^{25/12}\, n^{5/12} \right\rceil \qquad \left(\frac{5}{12} \approx 0.416667 < \frac{3}{7} \approx 0.428571\right).$$
  - **Theorem 3 (Self-contained $O_\varepsilon(n^{\sqrt{2}-1+\varepsilon})$ bound)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: Formalizing Katz–Tao's iterated popularity step from scratch in Lean 4 yields, for every $\varepsilon > 0$,
    $$f(n) = O_\varepsilon\!\left(n^{\sqrt{2} - 1 + \varepsilon}\right) \qquad \left(\sqrt{2} - 1 \approx 0.414214 < \frac{3}{7}\right).$$
  - **Corollary 4 ($O_\varepsilon(n^{1 - 1/\alpha + \varepsilon})$ bound & Arithmetic Kakeya Conjecture reduction)** `[b: rigorous modulo Katz–Tao 2002, Theorem 4.2, arXiv:math/0102135v1]`: Feeding Katz–Tao's advanced iteration over $\mathbb{Q}$ into our Lean-verified bridge gives $f(n) = O_\varepsilon(n^{1 - 1/\alpha + \varepsilon})$ (and hence $f(n) = O(n^{0.40303172})$), where $\alpha \approx 1.67513087$ is the unique root in $(1, 2)$ of $\alpha^3 - 4\alpha + 2 = 0$ ($1 - 1/\alpha \approx 0.4030317168$); and the Arithmetic Kakeya Conjecture over $\mathbb{Q}$ implies $f(n) = O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$.

---

## Context & Improvement Over Prior Art
Erdős and Surányi (1959) proved $(\log n)^c \ll f(n) \ll n^{1/2}$. Recent lower bounds give $\frac{\log n}{\log\log n} \ll f(n)$ (van Doorn 2026, `arXiv:2601.16972`) and $\liminf f(n)/\log n \ge 1/e$ (Kominers 2026, `arXiv:2607.10431v1`, transferred in `erdosproblemaday.com/report/709`). On the upper-bound side, the best previously known bound recorded on `erdosproblemaday.com/report/709` (following Star Fleet Math, July 2026) is
$$f(n) \le 7 \lceil n^{3/7} \rceil \le 14\, n^{3/7} \qquad (3/7 \approx 0.428571),$$
obtained from the 4-projection Bourgain–Katz–Tao lemma ($|G|^4 \le N^7$). While Green and Ruzsa (2019, Theorem 1.6) established the equivalence of the Arithmetic Kakeya Conjecture with Erdős–Selfridge's prime-multiples interval problem, and Tao (2025) surveyed rational complexity and projective invariance of finite-slope sum-difference exponents (confirming $\alpha \approx 1.67513\ldots$ as the best published upper bound), iterated Arithmetic Kakeya bounds beyond $3/7$ had not yet been connected or formalized for Erdős Problem #709.

Our contribution is twofold:
1. We formulate and formally prove in Lean 4 a clean, completely general **finite-slope Arithmetic Kakeya bridge** connecting rational sum-difference bounds `HasSD R β C` directly to `Erdos709.f n`.
2. We give a **100% self-contained Lean 4 formalization** of Katz–Tao's iterated popularity mechanism (Lemma 3.4 / Corollary 3.5 of *New bounds for Kakeya problems*, J. Anal. Math. 87 (2002), 231–263, `arXiv:math/0102135v1`) with explicit rational dual slopes and exact constants, strictly beating $3/7$ unconditionally in Lean 4 both non-asymptotically ($5/12$) and asymptotically ($\sqrt{2}-1+\varepsilon$), and reducing $f(n)$ to $O_\varepsilon(n^{0.403032+\varepsilon})$ modulo Katz–Tao Theorem 4.2.

---

## Proof Overview (Lean 4 Formalization in `lean/Erdos709Upper.lean`)

### 1. The Finite-Slope Sum-Difference Predicate & Hall Bridge (`Theorem 1`)
For $r \in \mathbb{Q}$ and $g = (a, b) \in \mathbb{Q}^2$, define the projection $\pi_r(a, b) := a + r b$. For a finite set of rational slopes $R \subset \mathbb{Q}$ and a finite set $G \subset \mathbb{Q}^2$, let $\mathrm{maxProj}(R, G) := \max_{r \in R} |\pi_r(G)|$. We define:
$$\mathrm{HasSD}(R, \beta, C) \iff 1 < \beta \;\land\; 0 < C \;\land\; \forall G \subset_{\mathrm{fin}} \mathbb{Q}^2,\; \bigl(\mathrm{snd}|_G \text{ injective} \implies |G| \le C \cdot \mathrm{maxProj}(R, G)^\beta\bigr).$$

Given nonempty $R \subset \mathbb{Q}$, let $Q = \prod_{r \in R} \mathrm{den}(r) \in \mathbb{N}_{\ge 1}$, let $z_r = Q r \in \mathbb{Z}$, $z_{\min} = \min_{r \in R} z_r$, and define the cleared integer block span
$$L(R) := \left(\max_{r \in R} z_r - \min_{r \in R} z_r\right) + 1 \in \mathbb{N}_{\ge 1}.$$

- **One-block lower bound (`one_block_of_SD`)**: Given $S \subseteq A$ with $2 \le d \le M$ for all $d \in S$ and any window start `start`, let $p_d = \mathrm{start} + (d - (\mathrm{start} \bmod d))$ be the first multiple of $d$ in $(\mathrm{start}, \mathrm{start} + M]$. For every $0 \le j < L(R)$, the integer $p_d + j d$ is a multiple of $d$ lying in the block $I = (\mathrm{start}, \mathrm{start} + L(R) M]$. Consider the finite set
  $$G := \bigl\{(p_d - z_{\min} d,\; Q d) : d \in S\bigr\} \subset \mathbb{Q}^2.$$
  Since $Q > 0$, `Prod.snd` is injective on $G$ and $|G| = |S|$. For each $r \in R$, setting $j_r = z_r - z_{\min} \in \{0, \dots, L(R) - 1\}$, we have the exact identity
  $$\pi_r(p_d - z_{\min} d,\; Q d) = p_d + (Q r - z_{\min}) d = p_d + j_r d \in \Gamma_I(S),$$
  where $\Gamma_I(S) = \{x \in I : \exists d \in S,\; d \mid x\}$. Therefore $\mathrm{maxProj}(R, G) \le |\Gamma_I(S)|$, and $\mathrm{HasSD}(R, \beta, C)$ immediately yields
  $$|S| \le C \cdot |\Gamma_I(S)|^\beta.$$

- **Disjoint-block Hall aggregation (`erdos_709_admissible_of_SD`, `erdos_709_f_le_of_SD`, `erdos_709_isBigO_of_SD`)**: Partition an interval of length $k \cdot L(R) \cdot M$ into $k$ disjoint consecutive blocks $I_0, \dots, I_{k-1}$ of length $L(R) M$. For any nonempty $S \subseteq A$ ($|S| \le n$), whenever $C n^{\beta - 1} \le k^\beta$, each block satisfies
  $$|S|^\beta = |S| \cdot |S|^{\beta - 1} \le C |\Gamma_{I_i}(S)|^\beta \cdot n^{\beta - 1} \le (k |\Gamma_{I_i}(S)|)^\beta \implies |S| \le k |\Gamma_{I_i}(S)|.$$
  Summing over $i = 0, \dots, k - 1$ and dividing by $k$ gives $|S| \le \sum_{i=0}^{k-1} |\Gamma_{I_i}(S)| \le |\Gamma(S)|$. By Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`, `hasDistinctMultiples_of_hall`), `HasDistinctMultiples A start (k * L(R) * M)` holds. Choosing $k = \lceil C^{1/\beta} n^{1 - 1/\beta} \rceil$ proves `IsAdmissible n (k * L(R))`, and since `{c | IsAdmissible n c}` is bounded below by $0$ for $n \ge 1$ (`bddBelow_isAdmissible`), `csInf_le` gives:
  $$\mathrm{Erdos709.f}(n) \le L(R) \cdot \left\lceil C^{1/\beta}\, n^{1 - 1/\beta} \right\rceil \qquad (\forall n \ge 1).$$

### 2. Self-Contained Katz–Tao Iterated Popularity Step (`hasSD_step`)
Starting from the trivial base case `hasSD_base : HasSD {0, 1} 2 1` (since $(\pi_0, \pi_1)$ is injective on $\mathbb{Q}^2$), we formalize Katz–Tao Lemma 3.4 / Corollary 3.5 directly with target slope $\infty$:

- **Dual slope identity (`dual_slope_identity`)**: Given $\mathrm{HasSD}(R_0, \beta, C_0)$, pick $r_0, r_* \in \mathbb{Q} \setminus R_0$ with $r_0 \neq r_*$, and $s \in \mathbb{Q} \setminus \{0\}$. For each $r \in R_0$, define the rational dual slope
  $$r' := \mathrm{dualSlope}(r_0, r_*, s, r) = r_0 + \frac{r - r_0}{s(r - r_*)} \in \mathbb{Q}.$$
  On the collision set $V := \{(g, g') \in G \times G : \pi_{r_0}(g) = \pi_{r_0}(g')\}$, letting $\nu(g, g') := s \pi_{r_*}(g) + g'.2$, exact field algebra gives the identity
  $$\frac{s(r_* - r_0)}{r - r_0}\,\pi_r(g) + \frac{s(r - r_*)}{r - r_0}\,\pi_{r'}(g') = \nu(g, g'),$$
  with both coefficients nonzero.

- **Pure-$\mathbb{N}$ iterated popularity & fiber pigeonhole (`iterated_popularity`, `fiber_pigeonhole`)**: Let $R = R_0 \cup \{r_0, r_*\} \cup \{r' : r \in R_0\}$ and $N = \mathrm{maxProj}(R, G)$.
  1. Fiber Cauchy–Schwarz (`fiber_cauchy_schwarz`) gives $|G|^2 \le N |V|$.
  2. Iterating `popularity_step` over the $m = |R_0|$ maps $\varphi_r(g, g') = (\pi_r(g), \pi_{r'}(g'))$ (each with image size $\le N^2$) produces $V' \subseteq V$ with $|V| \le 2^m |V'|$ such that every $(g, g') \in V'$ lies in a $\varphi_r$-fiber in $V$ of size $\ge |V| / (2^m N^2)$.
  3. By `fiber_pigeonhole`, there exists $\nu_0 \in \mathbb{Q}$ with $F' = V' \cap \nu^{-1}(\nu_0) \neq \emptyset$ and $|F| \le 2^m |F'|$, where $F = V \cap \nu^{-1}(\nu_0)$.
  4. On $F$, `Prod.snd` injectivity on $G$ implies that $\pi_{r_*}(g)$ determines $g'.2$, hence $g'$, hence $\pi_{r_0}(g) = \pi_{r_0}(g')$, and (since $r_0 \neq r_*$) determines $g$ itself. Thus $|F| \le N$ and `Prod.fst` is injective on $F$.
  5. Let $G' = \mathrm{fst}(F') \subseteq G$ ($|G'| = |F'|$). For every $r \in R_0$, on $F'$ the value $\pi_r(g)$ determines $\pi_{r'}(g')$ (via the dual-slope identity with $\nu = \nu_0$), and every $\varphi_r$-fiber in $V$ meeting $F'$ is contained entirely inside $F$ (again by the dual-slope identity). Counting disjoint fibers yields
     $$|\pi_r(G')| \cdot |V| \le 2^m N^2 |F| \qquad (\forall r \in R_0).$$
  6. Applying $\mathrm{HasSD}(R_0, \beta, C_0)$ to $G'$ gives
     $$|F| \le 2^m |F'| \le 2^m C_0 \left(\frac{2^m N^2 |F|}{|V|}\right)^\beta \implies |V|^\beta \le C_0 \cdot 2^{m(\beta + 1)} N^{2\beta} |F|^{\beta - 1} \le C_0 \cdot 2^{m(\beta + 1)} N^{3\beta - 1}.$$
  7. Combining with $|G|^{2\beta} \le N^\beta |V|^\beta$ and raising to $1/(2\beta)$ proves
     $$\mathrm{HasSD}\!\left(R,\; \frac{4\beta - 1}{2\beta},\; \bigl(C_0 \cdot 2^{|R_0|(\beta + 1)}\bigr)^{1/(2\beta)}\right).$$

### 3. Explicit $O(n^{5/12})$ Bound (`Theorem 2`) & Iterated $\sqrt{2} - 1$ Bound (`Theorem 3`)
- **Two explicit integer-slope steps (`hasSD_step1`, `hasSD_step2`, `erdos_709_five_twelfths`)**:
  - Step 1: $R_0 = \{0, 1\}$, $(r_0, r_*, s) = (-3, -1, 1) \implies R_1 = \{-3, -1, 0, 1\}$, $\beta_1 = 7/4$, $C_1 = 2^{3/2}$.
  - Step 2: $R_1 = \{-3, -1, 0, 1\}$, $(r_0, r_*, s) = (-5, -2, 1/2) \implies R_2 = \{-9, -5, -3, -2, -1, 0, 1, 3\}$ (8 integer slopes, $Q = 1$, $L(R_2) = 13$), $\beta_2 = 12/7$, $C_2 = 2^{25/7}$.
  - Applying `erdos_709_f_le_of_SD` yields $f(n) \le 13 \cdot \lceil 2^{25/12} n^{5/12} \rceil$ for all $n \ge 1$ (`erdos_709_five_twelfths`), and `Erdos709.f =O[atTop] (fun n => (n : ℝ) ^ (5 / 12 : ℝ))` (`erdos_709_isBigO_five_twelfths`).
- **Unbounded iteration (`exists_hasSD_betaSeq`, `erdos_709_sqrt2_minus_one`)**:
  Defining $\beta_0 = 2$ and $\beta_{k+1} = (4\beta_k - 1)/(2\beta_k)$, we prove $1 + \frac{\sqrt{2}}{2} < \beta_k \le 1 + \frac{\sqrt{2}}{2} + 2^{-k}$ (`betaSeq_gt_limit`, `betaSeq_gap`) and realize $\mathrm{HasSD}(R_k, \beta_k, C_k)$ inductively by taking $r_0 = \max(R_k) + 1$, $r_* = \max(R_k) + 2$, $s = 1$. Since $1 - 1/(1 + \sqrt{2}/2) = \sqrt{2} - 1$, choosing $k$ with $2^{-k} < \varepsilon$ yields `erdos_709_sqrt2_minus_one`:
  $$\forall \varepsilon > 0, \qquad \mathrm{Erdos709.f} = O\!\left(n^{\sqrt{2} - 1 + \varepsilon}\right).$$

### 4. Bridge to Katz–Tao (2002) Theorem 4.2 & Arithmetic Kakeya Conjecture (`Corollary 4`) `[b: modulo-cited]`
In Katz–Tao (2002, *New bounds for Kakeya problems*, J. Anal. Math. 87, 231–263, `arXiv:math/0102135v1`), Definition 3.1 formulates $SD(R_{\mathrm{KT}}, \beta)$ with target slope $-1$ (i.e., $\pi_{-1}(a, b) = a - b$ injective on $G$) and proper slopes $r \in (\mathbb{R} \cup \{\infty\}) \setminus \{-1\}$. Under the $\mathrm{GL}_2(\mathbb{Q})$ bijection $\Phi(a, b) := (a + b, a)$:
- $\pi_{-1}(\Phi(a, b)) = (a + b) - a = b = \pi_\infty(a, b)$, so $\mathrm{snd}|_G$ is injective iff $\pi_{-1}|_{\Phi(G)}$ is injective;
- for every $r \in \mathbb{Q} \setminus \{-1\}$, $\pi_r(\Phi(a, b)) = (1 + r)\,\pi_{1/(1+r)}(a, b)$, and $\pi_\infty(\Phi(a, b)) = \pi_0(a, b)$.

Thus any finite set of proper rational slopes $R_{\mathrm{KT}} \subset (\mathbb{Q} \cup \{\infty\}) \setminus \{-1\}$ satisfying Katz–Tao's $SD(R_{\mathrm{KT}}, \beta)$ over $Z = \mathbb{R}$ immediately yields `HasSD R β C` with the finite rational set $R = \{1/(1+r) : r \in R_{\mathrm{KT}} \setminus \{\infty\}\} \cup (\{0\} \text{ if } \infty \in R_{\mathrm{KT}})$ (absorbing small-$N$ cases into $C$ via $|G| \le N^2$). In Katz–Tao Theorem 4.2, the recursive slope set $R$ is constructed starting from the rational triple $T_0 = \{(0, 1, 2)\}$ and $R_0 = \{0, 1\}$:
- In coordinates $t = 1/(r + 1)$, the $\mathrm{PGL}_2(\mathbb{Q})$-stabilizer of $-1$ acts by affine maps $t \mapsto a t + \gamma$ ($a \in \mathbb{Q}^\times, \gamma \in \mathbb{Q}$); restricting to the 1-parameter translation subgroup $t \mapsto t + \gamma$ ($\gamma \in \mathbb{Q}$) avoids any finite set of forbidden slopes or duals by excluding only finitely many $\gamma \in \mathbb{Q}$, keeping $L(R_0) \subset (\mathbb{Q} \cup \{\infty\}) \setminus \{-1\}$.
- For distinct rational proper slopes $r_1, r_2, r_3, r_4$, the corner map $\nu_{r_4}(g_2, g_3) = s \pi_{r_1}(g_2) + \pi_{-1}(g_3)$ has rational parameter $s = (r_4 - r_3)/(r_4 - r_1) \in \mathbb{Q}^\times$, and each dual slope $r'$ is an explicit rational function of $(r_1, r_2, r_3, r_4, r)$, hence lies in $\mathbb{Q} \cup \{\infty\} \setminus \{-1\}$.
- The iteration map $g(\beta) = (3\beta^2 + 2\beta - 2)/(\beta^2 + 3\beta - 2)$ is strictly increasing and contracting on $[\alpha, 2]$ ($g'(\alpha) \approx 0.242 < 1$), converging monotonically to the unique root $\alpha \approx 1.67513087 \in (1, 2)$ of $\alpha^3 - 4\alpha + 2 = 0$. Given any $\delta > 0$, fixing a finite number of iterations $J$ with $g^{(J)}(2) < \alpha + \delta/2$ and then choosing the parameter $M$ in Theorem 4.2 sufficiently large at each of the $J$ steps keeps the accumulated additive loss $C(R_0)/M$ below $\delta/2$.

Applying our Lean-verified theorem `erdos_709_isBigO_of_SD` therefore yields:
$$\forall \varepsilon > 0, \qquad f(n) = O_\varepsilon\!\left(n^{1 - 1/\alpha + \varepsilon}\right) \qquad \bigl(1 - 1/\alpha = 0.403031716\ldots < 0.40303172\bigr),$$
in particular $f(n) = O(n^{0.40303172})$, and likewise any proof of the Arithmetic Kakeya Conjecture over $\mathbb{Q}$ ($\inf \beta = 1$) immediately gives $f(n) = O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$.

---

## Reproducibility & Mechanical Verification
1. **Lean 4 kernel verification** (against `google-deepmind/formal-conjectures`, Lean `v4.33.1`):
   - File: `lean/Erdos709Upper.lean` (imports `FormalConjectures.ErdosProblems.«709»` directly).
   - Verified theorems: `erdos_709_f_le_of_SD`, `erdos_709_isBigO_of_SD`, `hasSD_step`, `erdos_709_five_twelfths`, `erdos_709_isBigO_five_twelfths`, `erdos_709_sqrt2_minus_one`, and the single-pass axiom umbrella `erdos_709_all_headline` bundling all headline results.
   - Command (inside a checkout of `google-deepmind/formal-conjectures`):
     ```bash
     lake env lean /path/to/erdos-709/lean/Erdos709Upper.lean
     ```
     (Axiom audit `#print axioms Erdos709Upper.erdos_709_all_headline` is recorded in `verify/lean_report.json`.)
   - Result (`verify/lean_report.json`): `verdict: "accepted"`, zero `sorry`, zero `native_decide`, zero warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`.
2. **Independent from-scratch Python checker** (`verify/check.py`):
   - Command:
     ```bash
     python3 verify/check.py --self-test && python3 verify/check.py --verify
     ```
   - Result (`verify/report.json`): `verdict: "accepted"`, 2/2 positive controls accepted, 3/3 negative controls rejected, exact rational verification of $R_1, R_2$, recursion exponents through $k = 8$, 42 Kuhn bipartite-matching checks (including tight lengths and $n = 15, 16 > 13$), and 96 exact integer-power `HasSD` checks (zero floating-point tolerances).

## References (All Opened & Verified)
- P. Erdős and J. Surányi (1959), *Bemerkungen zu einer Aufgabe eines mathematischen Wettbewerbs*, Mat. Lapok 10, 39–48.
- N. H. Katz and T. Tao (2002), *New bounds for Kakeya problems*, J. Anal. Math. 87, 231–263 (`arXiv:math/0102135v1`).
- B. Green and I. Z. Ruzsa (2019), *On the arithmetic Kakeya conjecture of Katz and Tao*, Period. Math. Hungar. 78, 135–151 (`PMC6528801`).
- T. Tao (2025), *Sum-difference exponents for boundedly many slopes, and rational complexity*, `arXiv:2511.15135v1`.
- W. van Doorn (2026), *On the length of an interval that contains distinct multiples of the first $n$ positive integers*, Integers #A7 (`arXiv:2601.16972`).
- S. D. Kominers (2026), *Long Intervals Without Distinct Multiples of the First $n$ Positive Integers*, `arXiv:2607.10431v1`.

## AI & Verification Disclosure
- **Antigravity (Gemini Neon)**: Problem selection, proof architecture (finite-slope Arithmetic Kakeya bridge, explicit rational dual-slope construction, pure-$\mathbb{N}$ iterated popularity), Lean 4 formalization (`lean/Erdos709Upper.lean`), and independent hostile review (`reviews/adversarial_neon.md`).
- **DeepSeek Flash (`omp`)**: Broad scouting triage, literature verification, and blind cross-family adversarial audit (`reviews/adversarial_omp.md`).
- **Mechanical verifiers**: Lean 4 (`v4.33.1`, `tools/check_lean.sh`) verified `Erdos709Upper.lean` against `FormalConjectures.ErdosProblems.«709»` with zero `sorry` and axioms `[propext, Classical.choice, Quot.sound]`; an independent from-scratch Python checker (`verify/check.py`) passed all positive/negative controls and independent recomputation checks.
