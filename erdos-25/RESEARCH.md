# Research Blueprint & Proof — Erdős Problem #25 (Incoherent Moment Domination & Explicit Single-Scale Footprint Lower Bounds)

## 1. Objective & Honest Scope
We establish a fully self-contained, non-asymptotic, Lean-4-formalized structural lower bound for the **general (arbitrary, non-coherent)** setting of Erdős Problem #25. We explicitly claim `partial` (NOT `solved`): the full incoherent logarithmic-density conjecture remains open.

## 2. Definitions (Exact Finite-Period Formulation)
Let $Q \subset \mathbb{N}$ be a finite set of positive integers (`∀ q ∈ Q, 0 < q`), and let $a : \mathbb{N} \to \mathbb{Z}$ be an **arbitrary** residue assignment (no coherence condition $a_q \equiv a_r \pmod{\gcd(q, r)}$ is assumed). Let $L := \mathrm{lcm}(Q) > 0$.

- **Multiplicity function** on $x \in \mathbb{N}$:
  $$f_{Q,a}(x) := \#\bigl\{ q \in Q : (x : \mathbb{Z}) \equiv a(q) \pmod{q} \bigr\}, \qquad f_{Q,0}(x) := \#\bigl\{ q \in Q : q \mid x \bigr\}.$$
- **Periodic union density (exact Haar measure in $\widehat{\mathbb{Z}}$)**:
  $$\mu(Q, a) := \frac{\#\bigl\{ x \in \{0, \dots, L-1\} : \exists q \in Q,\; (x : \mathbb{Z}) \equiv a(q) \pmod{q} \bigr\}}{L} \in \mathbb{R}.$$
- **Delayed sieve survivor set (exact `Erdos25` predicate)** for a finite family $(Q, a)$:
  $$\mathrm{delayedSiftedSet}(Q, a) := \bigl\{ x \in \mathbb{N} : \forall q \in Q,\; (x : \mathbb{Z}) < q \lor (x : \mathbb{Z}) \not\equiv a(q) \pmod{q} \bigr\}.$$

## 3. AND-OR Proof Blueprint

### 3A. Lean-4-Formalized Core (`lean/Erdos25.lean`, all steps `(a)` elementary-rigorous & kernel-verified)

- **Lemma 1 `(a)` (Intersection Size of Congruences on $[0, L)$ — `card_modEq_range`, `card_inter_modEq_le`, `card_inter_modEq_zero`)**:
  For any finite tuple of positive divisors $q_1, \dots, q_k \mid L$ with $M = \mathrm{lcm}(q_1, \dots, q_k) \mid L$ and arbitrary residues $a_1, \dots, a_k \in \mathbb{Z}$:
  1. $\#\{ x \in [0, L) : \forall j,\, (x : \mathbb{Z}) \equiv a_j \pmod{q_j} \} \le L / M$.
  2. When $a_1 = \cdots = a_k = 0$, the cardinality is **exact**: $\#\{ x \in [0, L) : \forall j,\, q_j \mid x \} = L / M$.
  3. For $k = 1$ (a single modulus $q \mid L$) and any residue $a \in \mathbb{Z}$, the cardinality is **exact**: $\#\{ x \in [0, L) : (x : \mathbb{Z}) \equiv a \pmod{q} \} = L / q$.
  *Proof*: If the intersection is empty, its size is $0 \le L/M$. Otherwise pick $x_0 \in [0, L)$ in the intersection. Any $x \in [0, L)$ lies in the intersection iff $q_j \mid (x - x_0)$ for all $j$, iff $M \mid (x - x_0)$, iff $x \equiv x_0 \pmod M$, which has exact cardinality $L/M$ on $[0, L)$ since $M \mid L$.

- **Theorem 1 `(a)` (Exact All-Order Moment Domination — `moment_one_eq`, `moment_domination`, `moment_two_zero_eq`)**:
  For every finite $Q \subset \mathbb{N}_{>0}$, every arbitrary $a : \mathbb{N} \to \mathbb{Z}$, and every $k \in \mathbb{N}$:
  1. $\frac{1}{L} \sum_{x < L} f_{Q,a}(x) = \sum_{q \in Q} \frac{1}{q} = \frac{1}{L} \sum_{x < L} f_{Q,0}(x)$ (`moment_one_eq`).
  2. $\frac{1}{L} \sum_{x < L} f_{Q,a}(x)^k \le \frac{1}{L} \sum_{x < L} f_{Q,0}(x)^k$ (`moment_domination`).
  3. At $k = 2$, the coherent second moment has the exact formula $\frac{1}{L} \sum_{x < L} f_{Q,0}(x)^2 = \sum_{q \in Q} \sum_{r \in Q} \frac{1}{\mathrm{lcm}(q, r)}$ (`moment_two_zero_eq`).
  *Proof*: Expand $f_{Q,a}(x)^k$ as a sum over functions $f : \mathrm{Fin}\,k \to Q$ (`mult_pow_eq_sum_tuples`), swap summation with $x \in [0, L)$, and apply Lemma 1 termwise.

- **Theorem 2 `(a)` (Cauchy–Schwarz / Paley–Zygmund Footprint Lower Bound — `cauchy_schwarz_footprint`)**:
  For every finite $Q \subset \mathbb{N}_{>0}$, every subset $Q' \subseteq Q$, and every arbitrary $a : \mathbb{N} \to \mathbb{Z}$:
  $$\left(\sum_{q \in Q'} \frac{1}{q}\right)^2 \;\le\; \mu(Q, a) \cdot \left(\sum_{q \in Q'} \sum_{r \in Q'} \frac{1}{\mathrm{lcm}(q, r)}\right).$$
  *Proof*: First prove period-invariance of $\mu(Q, a)$ under passing from $L' = \mathrm{lcm}(Q')$ to $L = \mathrm{lcm}(Q)$ ($L' \mid L$), giving monotonicity $\mu(Q', a) \le \mu(Q, a)$ (`periodicDensity_mono`). Then apply Cauchy–Schwarz on $S = \{x < L' : \exists q \in Q',\, x \equiv a(q) \pmod q\}$: $(\sum_{x \in S} f_{Q',a}(x))^2 \le |S| \sum_{x \in S} f_{Q',a}(x)^2$, and invoke Theorem 1 ($k = 1, 2$).

- **Theorem 3 `(a)` (Divisor-Truncated Single-Scale Footprint Lower Bound — `sum_inv_lcm_le`, `divisor_truncated_footprint`)**:
  Let $Q_0 \ge 1$, let $Q \subset \mathbb{N}$ satisfy $\forall q \in Q,\; Q_0 \le 2q \land q \le Q_0$, and let $Q' \subseteq Q$ satisfy $\forall q \in Q',\; \tau(q) \le T$ ($T > 0$). Then for every arbitrary $a : \mathbb{N} \to \mathbb{Z}$:
  $$\sum_{q \in Q'} \sum_{r \in Q'} \frac{1}{\mathrm{lcm}(q, r)} \;\le\; \frac{4 \, |Q'| \, T}{Q_0} \qquad\text{and}\qquad \mu(Q, a) \;\ge\; \frac{|Q'|}{4 \, Q_0 \, T}.$$
  *Proof*: For $q, r \in Q'$, $\frac{1}{\mathrm{lcm}(q, r)} = \frac{\gcd(q, r)}{q r} \le \frac{4}{Q_0^2} \gcd(q, r)$. Using $\gcd(q, r) = \sum_{d \mid \gcd(q, r)} \varphi(d)$:
  $$\sum_{q, r \in Q'} \gcd(q, r) = \sum_{d=1}^{Q_0} \varphi(d) \, c(d)^2 \le \sum_{d=1}^{Q_0} d \cdot \frac{Q_0}{d} \cdot c(d) = Q_0 \sum_{q \in Q'} \tau(q) \le Q_0 |Q'| T,$$
  where $c(d) = \#\{q \in Q' : d \mid q\} \le \lfloor Q_0 / d \rfloor \le Q_0 / d$ and $\varphi(d) \le d$. Combining with $\sum_{q \in Q'} 1/q \ge |Q'|/Q_0$ and Theorem 2 yields $\mu(Q, a) \ge |Q'| / (4 Q_0 T)$.

- **Theorem 4 `(a)` (Explicit Non-Asymptotic Density-Only Lower Bound — `single_scale_footprint_harmonic`, `single_scale_footprint_log`)**:
  Let $Q_0 \ge 1$, let $Q \subset \mathbb{N}$ be nonempty with $\forall q \in Q,\; Q_0 \le 2q \land q \le Q_0$, let $\delta := |Q| / Q_0 > 0$, and let $H_{Q_0} := \sum_{d=1}^{Q_0} \frac{1}{d}$. Then for every arbitrary (incoherent) $a : \mathbb{N} \to \mathbb{Z}$:
  $$\mu(Q, a) \;\ge\; \frac{\delta^2}{16 \, H_{Q_0}} \;\ge\; \frac{\delta^2}{16 \, (\log Q_0 + 1)}.$$
  *Proof*: $\sum_{q=1}^{Q_0} \tau(q) = \sum_{d=1}^{Q_0} \lfloor Q_0 / d \rfloor \le Q_0 H_{Q_0}$. Choosing $T := 2 Q_0 H_{Q_0} / |Q| = 2 H_{Q_0} / \delta$ and $Q' := \{q \in Q : \tau(q) \le T\}$ forces $|Q \setminus Q'| \le |Q|/2$, hence $|Q'| \ge |Q|/2$. Applying Theorem 3 gives $\mu(Q, a) \ge \frac{|Q|/2}{4 Q_0 (2 Q_0 H_{Q_0}/|Q|)} = \frac{\delta^2}{16 H_{Q_0}}$. Finally $H_{Q_0} \le \log Q_0 + 1$ by induction using $\frac{1}{k+2} = 1 - \frac{k+1}{k+2} \le \log\frac{k+2}{k+1}$.

- **Theorem 5 `(a)` (Pointwise Bridge to Delayed Sieve of Erdős #25 — `delayedSiftedSet_eq_eventually`)**:
  For any finite family $(Q, a)$ and any $x \ge Q.\mathrm{sup}\,\mathrm{id}$ (i.e., $x \ge \max(Q)$ with $\max(\emptyset) = 0$),
  $$x \in \mathrm{delayedSiftedSet}(Q, a) \iff \neg\exists q \in Q,\; (x : \mathbb{Z}) \equiv a(q) \pmod{q}.$$

### 3B. Elementary Prose Corollaries & Asymptotic Remark (Not Formalized in Lean 4)

- **Corollary 5A `(a)` (Elementary prose — Density of Finite Delayed Sieves)**:
  For any finite $Q \subset \mathbb{N}_{>0}$ (so $L = \mathrm{lcm}(Q) > 0$) and arbitrary $a : \mathbb{N} \to \mathbb{Z}$, because $\mathrm{delayedSiftedSet}(Q, a)$ agrees pointwise for all $x \ge Q.\mathrm{sup}\,\mathrm{id}$ with an $L$-periodic subset of $\mathbb{N}$ having exact periodic proportion $1 - \mu(Q, a)$, its natural density (and hence its logarithmic density) exists and equals $1 - \mu(Q, a)$. Under the nonempty dyadic hypotheses of Theorem 4 ($Q_0 \ge 1$, nonempty $Q \subseteq [\lceil Q_0/2 \rceil, Q_0]$, $\delta = |Q|/Q_0$), this satisfies $1 - \mu(Q, a) \le 1 - \frac{\delta^2}{16(\log Q_0 + 1)}$; in particular, whenever $\delta \gg (\log Q_0)^{-C}$ (fixed $C \ge 0$, including $\delta = \Theta(1)$), the permanent footprint removed is $\mu(Q, a) \gg (\log Q_0)^{-(2C+1)}$ and cannot decay super-polynomially in $(\log Q_0)^{-1}$ (i.e., $o((\log Q_0)^{-K})$ for all $K > 0$).

- **Sharpness Remark `(b)` (Conditional on Turán 1934, J. London Math. Soc. s1-9(4), 274–276)**:
  Turán's second-moment bound $\sum_{q \le Q_0} (\omega(q) - \log\log Q_0)^2 = O(Q_0 \log\log Q_0)$ bounds the set of $q \le Q_0$ with $\omega(q) > (1+\eta)\log\log Q_0$ by $O(Q_0 / (\eta^2 \log\log Q_0))$. In the regime $\delta \gg (\log\log Q_0)^{-1/2 + \eta}$ (in particular fixed $\delta > 0$) and sufficiently large $Q_0$, combining Turán's bound with standard squarefull-part truncation gives $|Q'| \ge |Q|/2$ at $T = (\log Q_0)^{\log 2 + \varepsilon}$, improving the asymptotic exponent from $(\log Q_0)^{-1}$ to $(\log Q_0)^{-(\log 2 + \varepsilon)}$ ($\log 2 \approx 0.69315$). Our Lean 4 formalization proves the fully explicit, non-asymptotic Theorem 4 ($\ge \frac{\delta^2}{16(\log Q_0 + 1)}$) unconditionally for all $Q_0 \ge 1$ and all $\delta > 0$.

## 4. Wall Diagnosis for the Full Problem
`WALL`: Proving the full incoherent Erdős Problem #25 requires controlling delayed harmonic sums $\nu_X(B)$ across unboundedly many simultaneous scales without a common profinite shift $b \in \widehat{\mathbb{Z}}$ (where `royim7`'s single-shift maximal-divisor sieve does not apply). Conversely, because $(\log Q_0)^{-1}$ is still summable along sparse doubly-exponential scales $Q_{0,j} = 2^{2^j}$, Theorem 4 does not rule out counterexamples built from polynomial-in-$(\log Q_0)^{-1}$ footprints or multi-scale correlated congruence overlap.
