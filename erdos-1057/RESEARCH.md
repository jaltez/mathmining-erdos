# Research & AND-OR Blueprint — Erdős Problem #1057

## Target Theorem

Prove unconditionally that the Carmichael counting function
$$C(x) = \left|\{n \in \mathbb{N} : \operatorname{IsCarmichael}(n) \wedge n \le x\}\right|$$
satisfies
$$\lim_{x \to \infty} \frac{\log C(x)}{\log x} = 1,$$
matching the exact Formal Conjectures statement `Erdos1057.erdos_1057` (`FormalConjectures/ErdosProblems/1057.lean`, commit `9097e2f9`).

**Attribution notice:** All mathematical ideas and Lean proof developments in `lean/Erdos1057Solved.lean` are prior work of **Jensen Kohlmeyer, Liam Kruer, Will Howe, and Grant Huffman** (`JENW1N/erdos1057-lean`, commit `fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3`), with Lean formalization by Jensen Kohlmeyer and Liam Kruer and analytic Dirichlet $L$-function components (`OAI.NumberTheory.DirichletL...`) from OpenAI / OpenAI Codex. No original mathematical discovery is claimed here.

---

## AND-OR Proof Blueprint (traced to `lean/Erdos1057Solved.lean`, 393,157 lines)

The proof is an AND-chain of five formally connected stages (no unproved OR-branches remain):

### Node 1 — Exact Definitions & Reduction to Near-Linear Lower Bounds
- **Status:** `(a) elementary-rigorous` (Lean-verified).
- **Lean locations:**
  - `IsCarmichael` (line 31) and `Erdos1057.carmichaelCounting` (line 40), copied verbatim from `UPSTREAM_Carmichael.lean` and `UPSTREAM_1057.lean`.
  - `counting_limit_of_lower_bound` (line 201362), `target_of_lower_bound` (line 201389).
- **Mathematical content:** Since $0 \le C(x) \le x$ for all $x \ge 0$, $\frac{\log C(x)}{\log x} \le 1$ for $x > 1$. Therefore, proving that for every $\varepsilon > 0$ we eventually have $C(x) \ge x^{1-\varepsilon}$ implies $\lim_{x\to\infty} \frac{\log C(x)}{\log x} = 1$.

### Node 2 — Korselt's Criterion & Finite Bernoulli Subset-Product Transfer
- **Status:** `(a) elementary-rigorous` (Lean-verified).
- **Lean locations:**
  - `Bounty.isCarmichael_of_korselt` (line 171528), `Bounty.isCarmichael_prod_of_dvd` (line 171562), `Bounty.subset_family_card_le_carmichaelCounting` (line 171610).
  - `Bounty.finite_carmichael_transfer` (line 175480), `Bounty.finite_carmichael_counting_bound` (line 175586).
- **Mathematical content:** Given a finite set $P$ of primes in $(y/4, 5y]$ whose predecessors $p-1$ all divide a smooth modulus $L = \operatorname{lcm}_{p\in P}(p-1)$:
  1. Subgroup pruning eliminates poorly supported character directions in $(\mathbb{Z}/L\mathbb{Z})^\times$ while retaining a dense prime reservoir.
  2. Low-order characters have discrete separation from $1$; high-order characters are bounded using the nonnegative Fejér polynomial and an ambient prime character cancellation bound.
  3. Selecting primes independently via a Bernoulli distribution concentrates subset sizes near $y^\eta$ while giving a Fourier lower bound on the probability that $\prod_{p\in S} p \equiv 1 \pmod{L}$.
  4. Every subset $S \subseteq P$ with $|S| \ge 2$ and $\prod_{p\in S} p \equiv 1 \pmod{L}$ yields a distinct squarefree composite product satisfying Korselt's criterion (`p - 1 | L | n - 1`), hence a distinct Carmichael number $\le (5y)^{(1+\nu) y^\eta}$.

### Node 3 — Analytic Zero-Free Region ($\Re s > 23/24$) & Ambient Character Cancellation
- **Status:** `(a) elementary-rigorous` (Lean-verified from Mathlib Dirichlet $L$-functions; no unproved external axioms).
- **Lean locations:**
  - `OAI.ApplicationAudit.nonprincipal_LFunction_ne_zero` (line 354478): $\chi \ne 1, \Re s > 23/24 \implies L(s, \chi) \ne 0$.
  - `actual_zero_free` (line 354511) and `primitive_twistedPsi_power_saving` (line 354516).
  - `Bounty.WeakZeroFree.wideAmbientPrimeCancellation_of_zero_free` (line 355155).
- **Mathematical content:** From the $23/24$ zero-free half-plane for nonprincipal Dirichlet $L$-functions, smoothed explicit-formula / Perron estimates yield a twisted von Mangoldt bound $C x^{95/96} \log(qx)$ (exponent $\beta = 95/96$) and large-modulus prime character cancellation over $(y/4, 5y]$ for $\log L \le y^\delta \log(5y)$.

### Node 4 — Unconditional Wide Smooth Shifted-Prime Supply
- **Status:** `(a) elementary-rigorous` (Lean-verified).
- **Lean locations:**
  - `WideSmoothShiftedPrimeSupply` (line 249057; rescaled in `wide_smooth_supply_rescaled` at line 249094): for every $0 < \delta < 1/4$ and $\sigma > 0$, all sufficiently large $x$ admit primes $P \subset (2x, 33x]$ with $|P| \ge x^{1-\sigma}$ and $P^+(p-1) \le x^\delta$.
  - `candidate_uniform_numbered_residue_bounds` (line 392925) $\to$ `candidate_selected_residue_bounds` (line 393122) $\to$ `target_of_selected_residue_bounds` (line 369323).
- **Mathematical content:** A weighted candidate-integer construction on $(e^T, 16e^T]$ with smooth factor structure turns weighted shifted-prime mass ($2u+1$ prime) into cardinality of $P$. Sieve comparison against balanced/unbalanced composites reduces the error term to half-active block bounds, selected central moments, and uniform numbered signed residue bounds, all proved unconditionally in `Erdos1057Solved.lean`.

### Node 5 — Parameter Selection, Continuous Coverage & Endpoint Assembly
- **Status:** `(a) elementary-rigorous` (Lean-verified).
- **Lean locations:**
  - `asymptotic_density_parameters_at` (line 201721): explicit choice $e = \min\{\varepsilon/16, (1-\beta)/16, 1/32\}$, $\delta = e/8$, $\eta = \nu = e$, $\sigma = e/16$ (with $\beta = 95/96$).
  - `Bounty.target` (line 393134) and `Erdos1057.erdos_1057_solution` (line 393152).
- **Mathematical content:** Choosing parameters satisfying $\beta + 2\delta + 2\sigma < 1$, $2\delta + 4\sigma < \eta < 1 - \sigma$, and $1 - \varepsilon < \frac{1-\nu}{1+\nu}(1 - \eta - 2\sigma)$ transfers the discrete $y$-scale entropy bound to every sufficiently large real $x$, yielding $C(x) \ge x^{1-\varepsilon}$ eventually for every $\varepsilon > 0$ and thus `Erdos1057.erdos_1057_solution`.

---

## Gate 2 Computational Sanity Results (`experiments/sanity1057.py`)

- **Status:** `(d) computational only` (exact integer arithmetic, pure Python stdlib).
- Verified exact equivalence of the literal Formal Conjectures `IsCarmichael` definition (`b^(n-1) ≡ 1 (mod n)` for all coprime `1 ≤ b < n`, composite `n > 1`) and Korselt's criterion for every integer $0 \le n \le 50{,}000$ (0 mismatches).
- Enumerated all Carmichael numbers up to $10^6$ via Korselt's criterion and re-checked every Carmichael number and its neighbors $c \pm 1$ with the literal Fermat definition:
  - First 10 Carmichael numbers: `561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341`.
  - Exact counts matching OEIS A006931: $C(10^3)=1$, $C(10^4)=7$, $C(10^5)=16$, $C(10^6)=43$.
  - $\log C(x) / \log x$: `0.0` ($10^3$), `0.211275` ($10^4$), `0.240824` ($10^5$), `0.272245` ($10^6$) — illustrating the slow convergence of the asymptotic exponent toward $1$.
  - All positive controls and negative controls (`0, 1, 2, 3, 4, 9, 15, 341, 560, 563, 1104, 1728, 561^2 = 314721`) behaved as expected.
