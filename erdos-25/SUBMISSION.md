# Incoherent Moment Domination & Non-Asymptotic Single-Scale Footprint Lower Bounds for Erdős Problem #25

## Exact Statement Worked On
We work directly against the formalization of Erdős Problem #25 in `FormalConjectures.ErdosProblems.«25»` (`Erdos25.erdos_25`):

> Let $n_1 < n_2 < \cdots$ be an arbitrary strictly increasing sequence of positive integers, each with an associated single residue class $a_i \pmod{n_i}$. Let $A$ be the set of integers $n \in \mathbb{N}$ such that for every $i$, either $n < n_i$ or $n \not\equiv a_i \pmod{n_i}$. Must the logarithmic density of $A$ exist?

## Summary of Result
- **Type**: `PARTIAL` (establishes unconditional, non-asymptotic, Lean-4-verified moment domination and single-scale footprint lower bounds for the **general, completely arbitrary non-coherent** residue case of Erdős #25; the full incoherent logarithmic-density conjecture of #25 remains open).
- **Epistemic Summary**:
  - **Theorem 1 (Exact All-Order Moment Domination)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: For every finite set $Q \subset \mathbb{N}_{>0}$, every **completely arbitrary (non-coherent)** residue assignment $a : \mathbb{N} \to \mathbb{Z}$, and every $k \in \mathbb{N}$, letting $L = \mathrm{lcm}(Q)$ and $f_{Q,a}(x) = \#\{q \in Q : x \equiv a(q) \pmod{q}\}$,
    $$\frac{1}{L}\sum_{x=0}^{L-1} f_{Q,a}(x) = \sum_{q \in Q}\frac{1}{q}, \qquad \frac{1}{L}\sum_{x=0}^{L-1} f_{Q,a}(x)^k \;\le\; \frac{1}{L}\sum_{x=0}^{L-1} f_{Q,0}(x)^k,$$
    with exact coherent second moment $\frac{1}{L}\sum_{x=0}^{L-1} f_{Q,0}(x)^2 = \sum_{q,r \in Q} \frac{1}{\mathrm{lcm}(q, r)}$.
  - **Theorem 2 (Incoherent Cauchy–Schwarz / Paley–Zygmund Footprint Bound)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: For every $Q' \subseteq Q \subset \mathbb{N}_{>0}$ and every arbitrary $a : \mathbb{N} \to \mathbb{Z}$, the exact periodic union density $\mu(Q, a) = \frac{1}{L}\#\{x < L : \exists q \in Q,\; x \equiv a(q) \pmod{q}\}$ satisfies
    $$\left(\sum_{q \in Q'} \frac{1}{q}\right)^2 \;\le\; \mu(Q, a) \cdot \sum_{q \in Q'}\sum_{r \in Q'} \frac{1}{\mathrm{lcm}(q, r)}.$$
  - **Theorem 3 (Divisor-Truncated Single-Scale Footprint Lower Bound)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: For every $Q_0 \ge 1$, every dyadic family $Q \subseteq [\lceil Q_0/2\rceil, Q_0]$, every $Q' \subseteq Q$ with $\tau(q) \le T$ ($T > 0$) for all $q \in Q'$, and every arbitrary $a : \mathbb{N} \to \mathbb{Z}$,
    $$\sum_{q \in Q'}\sum_{r \in Q'} \frac{1}{\mathrm{lcm}(q, r)} \;\le\; \frac{4\,|Q'|\,T}{Q_0} \qquad\text{and}\qquad \mu(Q, a) \;\ge\; \frac{|Q'|}{4\,Q_0\,T}.$$
  - **Theorem 4 (Explicit Unconditional Density-Only Lower Bound)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: For every $Q_0 \ge 1$, every nonempty dyadic $Q \subseteq [\lceil Q_0/2\rceil, Q_0]$ of density $\delta = |Q|/Q_0 > 0$, and every arbitrary (incoherent) $a : \mathbb{N} \to \mathbb{Z}$,
    $$\mu(Q, a) \;\ge\; \frac{\delta^2}{16\,H_{Q_0}} \;\ge\; \frac{\delta^2}{16\,(\log Q_0 + 1)}, \qquad H_{Q_0} = \sum_{d=1}^{Q_0}\frac{1}{d}.$$
  - **Theorem 5 (Pointwise Bridge to the Delayed Sieve of Erdős #25)** `[a: elementary-rigorous, Lean 4 kernel-verified]`: For any finite $(Q, a)$ and all $x \ge Q.\mathrm{sup}\,\mathrm{id}$ (i.e., $x \ge \max(Q)$ with the convention $\max(\emptyset) = 0$), the delayed-sieve predicate of `FormalConjectures.ErdosProblems.«25»` coincides pointwise with the periodic complement $x \notin \bigcup_{q \in Q} (a(q) + q\mathbb{Z})$.
  - **Corollary 5A (Permanent Density Footprint)** `[a: elementary-rigorous, prose]`: For any finite $Q \subset \mathbb{N}_{>0}$ and arbitrary $a : \mathbb{N} \to \mathbb{Z}$, because the finite delayed sieve agrees with an $L$-periodic set ($L = \mathrm{lcm}(Q) > 0$) of natural density $1 - \mu(Q, a)$ for all $x \ge Q.\mathrm{sup}\,\mathrm{id}$, its natural density and logarithmic density both exist and equal $1 - \mu(Q, a)$; under the nonempty dyadic hypotheses of Theorem 4 ($Q_0 \ge 1$, nonempty $Q \subseteq [\lceil Q_0/2 \rceil, Q_0]$, $\delta = |Q|/Q_0$), this satisfies $1 - \mu(Q, a) \le 1 - \frac{\delta^2}{16(\log Q_0 + 1)}$.

---

## Context & Relationship to Prior Art
- **Davenport & Erdős (1951)** proved existence of logarithmic density in the unshifted ($a_i \equiv 0$) case, where the logarithmic density equals the lower asymptotic density of the set of multiples.
- **Erdős Problem #486** (`erdosproblems.com/486`, the multi-residue generalization allowing subsets $X_n \subseteq \mathbb{Z}/n\mathbb{Z}$ per modulus) has a 2026 preprint by S. Wang (`github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf`) claiming a negative answer via a multi-residue delayed-sieve construction.
- **P. Chojecki (March 2026)** resolved special cases of #25 (summable reciprocals $\sum 1/n_i < \infty$, pairwise coprime moduli).
- **J. C. Osorio Oviedo (December 2026, submission `royim7`)** proved the **coherent** case ($a_q \equiv a_r \pmod{\gcd(q, r)}$ for all $q, r$, equivalently a single common profinite shift $b \in \widehat{\mathbb{Z}}$), explicitly noting that arbitrary non-coherent assignments (even prescribing opposite parities on even moduli) fall outside that framework and remain open.

Our contribution addresses the **completely arbitrary non-coherent regime** directly and with full Lean 4 kernel verification:
1. It proves that **no incoherent assignment can inflate any $k$-th covering moment** above the coherent $a \equiv 0$ baseline (`moment_domination`).
2. It converts moment domination into an **explicit, non-asymptotic footprint lower bound** (`single_scale_footprint_harmonic`, `single_scale_footprint_log`) valid for every $Q_0 \ge 1$ and every residue map $a : \mathbb{N} \to \mathbb{Z}$.
3. **Quantitative Single-Scale Obstruction**: Whenever a single-scale dyadic block has density decaying at most polynomially in $(\log Q_0)^{-1}$ (i.e., $\delta \gg (\log Q_0)^{-C}$ for fixed $C \ge 0$, including constant density $\delta = \Theta(1)$), its periodic union footprint satisfies $\mu(Q, a) \gg (\log Q_0)^{-(2C+1)}$ and therefore **cannot decay super-polynomially in $(\log Q_0)^{-1}$** (i.e., cannot be $o((\log Q_0)^{-K})$ for all $K > 0$, such as $\exp(-\Omega(\sqrt{\log Q_0}))$), regardless of how incoherently the residues $a(q)$ are chosen. Conversely, because $(\log Q_0)^{-1}$ remains summable along doubly-exponential scales $Q_{0,j} = 2^{2^j}$, Theorem 4 by itself does not rule out constant-density single-scale constructions whose footprints decay polynomially in $(\log Q_0)^{-1}$ or multi-scale correlated constructions.

---

## Proof Overview (Lean 4 Formalization in `lean/Erdos25.lean`)

### 1. Exact Congruence Intersections & All-Order Moment Domination (`Theorem 1`)
Let $Q \subset \mathbb{N}_{>0}$ be finite, $L = \mathrm{lcm}(Q) > 0$, and $a : \mathbb{N} \to \mathbb{Z}$ arbitrary.
- For any positive $M \mid L$ and $r \in \mathbb{Z}$, `card_modEq_range` constructs an explicit bijection $k \mapsto k M + (r \bmod M)$ from $\{0, \dots, L/M - 1\}$ onto $\{x < L : x \equiv r \pmod M\}$, proving exact cardinality $L/M$.
- For any $k$-tuple $f : \mathrm{Fin}\,k \to Q$ with $M = \mathrm{lcm}(f) \mid L$, let $S_f = \{x < L : \forall i,\, x \equiv a(f_i) \pmod{f_i}\}$. If $S_f = \emptyset$, $|S_f| = 0 \le L/M$. Otherwise, fixing $x_0 \in S_f$, every $x \in S_f$ satisfies $f_i \mid (x - x_0)$ for all $i$, hence $M \mid (x - x_0)$, so $S_f \subseteq \{x < L : x \equiv x_0 \pmod M\}$ and $|S_f| \le L/M$ (`card_inter_modEq_le`). When $a \equiv 0$, $S_f = \{x < L : M \mid x\}$ has exact cardinality $L/M$ (`card_inter_modEq_zero`).
- Expanding $f_{Q,a}(x)^k = \sum_{f \in Q^k} \mathbf{1}_{\forall i,\, x \equiv a(f_i) \pmod{f_i}}$ (`mult_pow_eq_sum_tuples`), swapping sums with $x \in [0, L)$, and comparing termwise proves `moment_domination` for all $k \in \mathbb{N}$, together with exact first-moment invariance (`moment_one_eq`) and the exact coherent second moment `moment_two_zero_eq`.

### 2. Period-Invariance, Monotonicity & Cauchy–Schwarz Footprint (`Theorem 2`)
For any $Q' \subseteq Q$, $L' = \mathrm{lcm}(Q') \mid L = \mathrm{lcm}(Q)$. The explicit bijection $(r, j) \mapsto j L' + r$ (`unionCard_mul`) establishes exact period-invariance (`periodicDensity_eq_of_dvd`) and hence monotonicity $\mu(Q', a) \le \mu(Q, a)$ (`periodicDensity_mono`). Restricting to the covered support $S = \{x < L' : \exists q \in Q',\, x \equiv a(q) \pmod q\}$ where $f_{Q',a}(x)$ is supported, discrete Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) combined with `moment_one_eq`, `moment_domination` ($k = 2$), `moment_two_zero_eq`, and `periodicDensity_mono` yields `cauchy_schwarz_footprint`:
$$\left(\sum_{q \in Q'} \frac{1}{q}\right)^2 \;\le\; \mu(Q, a) \cdot \sum_{q, r \in Q'} \frac{1}{\mathrm{lcm}(q, r)}.$$

### 3. Euler Totient $\gcd$ Expansion & Divisor-Truncated Bound (`Theorem 3`)
Assume $Q_0 \ge 1$, $Q' \subseteq Q \subseteq [\lceil Q_0/2\rceil, Q_0]$, and $\tau(q) \le T$ ($T > 0$) on $Q'$.
1. Using $\gcd(q, r)\,\mathrm{lcm}(q, r) = qr$ and $2q \ge Q_0, 2r \ge Q_0$, we have $\frac{1}{\mathrm{lcm}(q, r)} \le \frac{4}{Q_0^2}\gcd(q, r)$.
2. Expanding $\gcd(q, r) = \sum_{d \mid \gcd(q, r)} \varphi(d)$ (`Nat.sum_totient`) and letting $c(d) = \#\{q \in Q' : d \mid q\}$,
   $$\sum_{q, r \in Q'} \gcd(q, r) = \sum_{d=1}^{Q_0} \varphi(d)\,c(d)^2.$$
3. Since $c(d) \le \lfloor Q_0/d \rfloor$ (`card_multiples_Icc_le`) and $\varphi(d) \le d$ (`Nat.totient_le`), $\varphi(d)\,c(d) \le Q_0$ for all $1 \le d \le Q_0$. Therefore
   $$\sum_{d=1}^{Q_0} \varphi(d)\,c(d)^2 \le Q_0 \sum_{d=1}^{Q_0} c(d) = Q_0 \sum_{q \in Q'} \tau(q) \le Q_0 |Q'| T,$$
   proving `sum_inv_lcm_le`: $\sum_{q, r \in Q'} \frac{1}{\mathrm{lcm}(q, r)} \le \frac{4|Q'|T}{Q_0}$.
4. Combining with $\sum_{q \in Q'} \frac{1}{q} \ge \frac{|Q'|}{Q_0}$ and Theorem 2 gives `divisor_truncated_footprint`: $\mu(Q, a) \ge \frac{|Q'|}{4 Q_0 T}$.

### 4. Markov Divisor Truncation & Explicit Logarithmic Bound (`Theorem 4`)
Double-counting divisors on $[1, Q_0]$ gives $\sum_{q=1}^{Q_0} \tau(q) \le Q_0 H_{Q_0}$ (`sum_divisors_le_harmonic`). Setting $T := \frac{2 Q_0 H_{Q_0}}{|Q|} = \frac{2 H_{Q_0}}{\delta}$ and $Q' := \{q \in Q : \tau(q) \le T\}$, Markov's inequality forces $|Q \setminus Q'| \le |Q|/2$, hence $|Q'| \ge |Q|/2$. Applying Theorem 3 immediately gives
$$\mu(Q, a) \ge \frac{|Q|/2}{4 Q_0 (2 Q_0 H_{Q_0} / |Q|)} = \frac{\delta^2}{16 H_{Q_0}}$$
(`single_scale_footprint_harmonic`). By induction using $1 - \frac{k+1}{k+2} = \frac{1}{k+2} \le \log\frac{k+2}{k+1}$ (`Real.one_sub_inv_le_log_of_pos`), we prove $H_{Q_0} \le \log Q_0 + 1$ for all $Q_0 \ge 1$ (`harmonic_le_log_add_one`), yielding `single_scale_footprint_log`:
$$\mu(Q, a) \ge \frac{\delta^2}{16 (\log Q_0 + 1)}.$$

*(Remark on asymptotic sharpness `[b: modulo Turán 1934]`)*: Turán's second-moment bound $\sum_{q \le Q_0} (\omega(q) - \log\log Q_0)^2 = O(Q_0 \log\log Q_0)$ bounds the exceptional set $\{q \le Q_0 : \omega(q) > (1+\eta)\log\log Q_0\}$ by $O(Q_0 / (\eta^2 \log\log Q_0))$. In the regime $\delta \gg (\log\log Q_0)^{-1/2 + \eta}$ (in particular for fixed $\delta > 0$) and sufficiently large $Q_0$, combining Turán's bound with standard squarefull-part truncation yields $|Q'| \ge |Q|/2$ at $T = (\log Q_0)^{\log 2 + \varepsilon}$, improving the asymptotic exponent from $(\log Q_0)^{-1}$ to $(\log Q_0)^{-(\log 2 + \varepsilon)}$ ($\log 2 \approx 0.69315$). Our Lean 4 formalization deliberately proves the fully explicit, non-asymptotic Theorem 4 valid for every $Q_0 \ge 1$ and every $\delta > 0$.

### 5. Bridge to the Delayed Sieve of Erdős #25 (`Theorem 5` & `Corollary 5A`)
- **Lean-verified pointwise theorem (`delayedSiftedSet_eq_eventually`)**: Defining `delayedSiftedSet Q a := { x : ℕ | ∀ q ∈ Q, (x : ℤ) < q ∨ ¬((x : ℤ) ≡ a q [ZMOD (q : ℤ)]) }` (matching verbatim the predicate inside `FormalConjectures.ErdosProblems.«25»`), we prove that for any finite $Q \subset \mathbb{N}$ and all $x \ge Q.\mathrm{sup}\,\mathrm{id}$ (i.e., $x \ge \max(Q)$ with $\max(\emptyset) = 0$), $x \in \mathrm{delayedSiftedSet}(Q, a) \iff \neg\exists q \in Q,\; x \equiv a(q) \pmod q$.
- **Elementary prose corollary (`Corollary 5A`, not formalized in Lean 4)**: For any finite $Q \subset \mathbb{N}_{>0}$ (so $L = \mathrm{lcm}(Q) > 0$) and arbitrary $a : \mathbb{N} \to \mathbb{Z}$, the right-hand side defines an $L$-periodic set with exact density $1 - \mu(Q, a)$ on every period $[kL, (k+1)L)$. Modifying finitely many elements $x < Q.\mathrm{sup}\,\mathrm{id}$ leaves both natural density and logarithmic density unchanged and equal to $1 - \mu(Q, a)$. Under the nonempty dyadic hypotheses of Theorem 4 ($Q_0 \ge 1$, nonempty $Q \subseteq [\lceil Q_0/2\rceil, Q_0]$, $\delta = |Q|/Q_0$), Theorem 4 gives $1 - \mu(Q, a) \le 1 - \frac{\delta^2}{16(\log Q_0 + 1)}$.

---

## Wall Diagnosis for the Full Problem
Proving the full incoherent Erdős Problem #25 requires controlling delayed harmonic sums $\nu_X(B)$ across unboundedly many simultaneous scales without a common profinite shift $b \in \widehat{\mathbb{Z}}$ (where `royim7`'s single-shift maximal-divisor sieve does not apply). Conversely, because $(\log Q_0)^{-1}$ is still summable across doubly-exponential scales $Q_{0,j} = 2^{2^j}$, Theorem 4 does not rule out counterexamples with footprints decaying polynomially in $(\log Q_0)^{-1}$ or multi-scale correlated congruence overlap.

---

## Reproducibility & Mechanical Verification
1. **Lean 4 kernel verification** (against `google-deepmind/formal-conjectures`, Lean `v4.33.1`):
   - File: `lean/Erdos25.lean` (uses targeted Mathlib imports, verified inside `google-deepmind/formal-conjectures`, matching the delayed-sieve predicate of `FormalConjectures.ErdosProblems.«25»` verbatim).
   - Verified headline bundle: `Erdos25Footprint.erdos_25_all_headline` (combining `moment_domination`, `cauchy_schwarz_footprint`, `divisor_truncated_footprint`, `single_scale_footprint_log`, and `delayedSiftedSet_eq_eventually`, with `moment_one_eq`, `moment_two_zero_eq`, `sum_inv_lcm_le`, and `single_scale_footprint_harmonic` as transitive kernel-checked dependencies).
   - Command (inside a checkout of `google-deepmind/formal-conjectures`):
     ```bash
     lake env lean /path/to/erdos-25/lean/Erdos25.lean
     ```
   - Result (`verify/lean_report.json`): `verdict: "accepted"`, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`.
2. **Independent from-scratch Python checker** (`verify/check.py`):
   - Command:
     ```bash
     python3 verify/check.py --self-test && python3 verify/check.py --verify
     ```
   - Result (`verify/report.json`): `verdict: "accepted"`, 5/5 positive controls accepted, 4/4 negative controls rejected, exact rational `Fraction` verification across 15 dyadic families ($Q_0 \in [4, 24]$) and 105 residue assignments (coherent, explicitly verified non-coherent including negative residues, and greedy-min-footprint), cross-checking direct period-$L$ enumeration against independent iterated CRT moment summation, the Euler totient $\gcd$ identity, and exact-`Fraction` recomputation of the Theorem 3 sums/bounds (all 4 large rows) and Theorem 4 bounds (all 6 exact rows) in `experiments/results.json`.

## References (All Opened & Verified)
- H. Davenport and P. Erdős (1951), *On sequences of positive integers*, J. Indian Math. Soc. (N.S.) 15, 19–24.
- P. Turán (1934), *On a theorem of Hardy and Ramanujan*, J. London Math. Soc. s1-9(4), 274–276, DOI: `10.1112/jlms/s1-9.4.274`.
- P. Erdős (1995), *Some of my favourite problems in number theory, combinatorics, and geometry*, Resenhas IME-USP 2(2), 165–186.
- T. F. Bloom, *Erdős Problem #25* (`https://www.erdosproblems.com/25`) and *Erdős Problem #486* (`https://www.erdosproblems.com/486`, linking S. Wang (2026), `https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf`).
- P. Chojecki (2026), *On Erdős Problem #25*, `ulam.ai/research/erdos25.pdf` (cited in `erdosproblems.com/forum/thread/25`).
- J. C. Osorio Oviedo (2026), *Coherent case of Erdős Problem #25*, `erdosproblemaday.com/submission/royim7`.

## AI & Verification Disclosure
- **Antigravity (Gemini Neon)**: Problem selection, proof blueprint (all-order incoherent moment domination, Euler totient $\gcd$ bound, Markov divisor truncation, delayed-sieve pointwise bridge), Lean 4 formalization (`lean/Erdos25.lean`), independent checker (`verify/check.py`), and blind adversarial review (`reviews/adversarial_neon.md`).
- **DeepSeek Flash (`omp`)**: Broad scouting triage, literature screening, and blind cross-family adversarial review (`reviews/adversarial_omp.md`).
- **Mechanical verifiers**: Lean 4 (`tools/check_lean.sh`) verified `Erdos25Footprint.erdos_25_all_headline` inside the `google-deepmind/formal-conjectures` environment (with `delayedSiftedSet` matching the delayed-sieve predicate of `FormalConjectures.ErdosProblems.«25»` verbatim) with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]`; independent from-scratch Python checker (`verify/check.py`) passed all positive/negative controls and independent CRT/direct recomputation checks.
