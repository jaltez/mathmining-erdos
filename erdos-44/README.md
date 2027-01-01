# Lean 4 Kernel-Verified Partial Results for Erdős Problem #44: Density `1/√2` for All Prefixes and Density One for Prefixes of Size ≤ 2

## Exact Statement Worked On
We work against the exact formalization in `google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/44.lean` (commit `9097e2f9`, namespace `Erdos44`), with
`IsSidon` imported from `FormalConjecturesForMathlib.Combinatorics.Basic`:

```lean
theorem erdos_44 : ∀ᵉ (N ≥ (1 : ℕ)) (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) →
    ∀ᵉ (ε > (0 : ℝ)), ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
      IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card := by
  sorry
```

In words: for every $N \ge 1$, every Sidon set $A \subseteq \{1,\dots,N\}$ and every
$\varepsilon>0$, is there $M>N$ and $B \subseteq \{N+1,\dots,M\}$ such that $A\cup B$ is Sidon
and $|A\cup B| \ge (1-\varepsilon)\sqrt M$? The open content is the density-one threshold
$(1-\varepsilon)\sqrt M$. This note proves, and machine-checks in Lean 4, the folklore
**partial result** with constant $1/\sqrt2$:

```lean
theorem Erdos44Quantitative.erdos_44_one_div_sqrt_two
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hAs : IsSidon (A : Set ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc (N + 1) M ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ)
```

## Summary of Result
- **Type:** `PARTIAL` — does **not** solve Erdős Problem #44. The coefficient is
  $1/\sqrt2 \approx 0.7071$ instead of the required $1-\varepsilon$; $1/\sqrt2 < 1$.
  It is a strictly weaker theorem than the upstream `Erdos44.erdos_44`; no exact-type
  bridge or equality with the upstream statement is claimed.
- **Epistemic status:** `(a) elementary-rigorous` and **Lean 4 kernel-verified**. Every step
  is closed with zero `sorry`, zero `native_decide`, and axioms
  $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$.
- **Positioning:** this is a **formal verification of a known folklore baseline**, not new
  mathematics and not a priority claim. The open core of #44 (density arbitrarily close to
  $1$) remains open; stronger partial results already exist for fixed prefixes (Javi Lopez,
  EPD submission `x3657u`, 2026-12-25, verdict PARTIAL: every fixed Sidon prefix of size
  $k$ extends with density $>1/\sqrt2$, for $k=4$ up to $25/24-5/(8e)\approx0.81174$).
- **What is new here:** a self-contained Lean 4 kernel-checked proof of the folklore
  quantitative extension bound (to our knowledge the first such formalization for #44; we
  make no claim about unpublished Lean files and no priority claim), plus reusable
  kernel-checked components: a from-scratch Bose–Chowla Sidon construction over
  $\mathbb{F}_{p^2}$ and a separated-block extension lemma with an explicit $4|A|^2$
  deletion budget.
- **Headline theorem:** `Erdos44Quantitative.erdos_44_one_div_sqrt_two` (exact statement
  above). Supporting theorems in `lean/Erdos44.lean`:
  - `Erdos44Quantitative.exists_sidon_finset`: for every prime $p$ there is a Sidon set
    $S \subseteq \{0,\dots,p^2-2\}$ with $|S|=p$ (Bose–Chowla).
  - `Erdos44Quantitative.extend_separated`: if $A\subseteq[1,N]$ and $S\subseteq[0,L]$ are
    Sidon, then there exists $B \subseteq [N+1,\,2L+3N+2]$ with $A\cup B$ Sidon and
    $|S| \le |B| + 4|A|^2$.
  - `Erdos44Quantitative.sqrt_quad_le`: the elementary inequality
    $\sqrt{x^2+c} \le x + c/(2x)$ for $x>0$, $c\ge0$.

## Update (2027-01-01): Density One for Prefixes of Size ≤ 2
The Lean development now proves a second, strictly stronger partial theorem in the same file
(`lean/Erdos44.lean`, 1395 lines, namespace `Erdos44Quantitative`):

```lean
theorem Erdos44Quantitative.erdos_44_density_one_of_card_le_two
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hAs : IsSidon (A : Set ℕ)) (hAcard : A.card ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc (N + 1) M ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      (1 - ε) * Real.sqrt (M : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ)
```

**Statement fidelity and positioning.** This is the optimal coefficient `1 − ε` for the special
case `|A| ≤ 2`, i.e. the case of the empty set, a singleton, or a two-point prefix. The
mathematics is known (the EPD #44 write-up records density one for `|A| ≤ 2`; the case
`|A| = 1` follows from modular Sidon translates, and `|A| = 2` additionally uses the difference
coverage of the Bose–Chowla set), and this note makes no novelty claim for the statement.
What is new is the **Lean 4 kernel verification** of this case, extending the previously
formalized `1/√2` theorem. The general problem #44 (arbitrary prefix size, coefficient one)
remains open; `|A| = 3` (Sawin) and `|A| ≥ 4` are not claimed.

**Proof idea (all in `lean/Erdos44.lean`, Section `DensityOneSmall`).**
1. *Modular Bose–Chowla.* If `A` is the `bcSet` for a prime `p`, then `A` is Sidon modulo
   `V = p² − 1` (`ModSidon V A`, `bcSet_modSidon`): an equality of exponents modulo `V`
   reduces to an equality of `g`-powers and is handled by the same four-point argument.
2. *Difference coverage.* For `0 < d < p + 1`, the residue `d` is a difference of two
   `bcSet` exponents modulo `V` (`bcSet_diff_cover`). Indeed, `g^d` is not scalar
   (`pow_not_mem_range_of_not_dvd`: a scalar `g^d` would force `(p+1) | d`), and the map
   `(x,y) ↦ x − g^d y` from `(ZMod p)²` to `K p` is injective between `p²`-element sets,
   hence surjective; solving `x − g^d y = g(g^d − 1)` gives `phi x = g^d · phi y`.
3. *Translate and trim.* Choose a shift `t` modulo `V` so that the shifted Bose–Chowla set
   `S = {(s+t) mod V : s ∈ bcSet}` contains `A` (for `|A| = 2` use the covered difference
   `a₂ − a₁`, `shift_contains_pair`). Keep `B = S.filter (N < ·)`; then `A ∪ B ⊆ S` is Sidon
   as integers, `B ⊆ [N+1, M]` with `M = p² − 2`, and at most `2N+1` elements of `S` lie in
   `[0,N]` (distinct positive differences of such elements are distinct integers in `[1,N]`,
   `card_filter_le_of_modSidon`). Hence `|A ∪ B| ≥ p − (2N+1)`.
4. *Choice of prime and conclusion.* Choose a prime `p` with `2N+2 < p` and `2N+1 < ε p`
   (Bertrand). Since `√M ≤ p`,
   `(1−ε)√M ≤ (1−ε)p ≤ p − (2N+1) ≤ |A ∪ B|` for `ε ≤ 1` (and trivially for `ε > 1`).

**Mechanical verification of the update.**
- `tools/check_lean.sh --file problems/erdos-44/lean/Erdos44.lean --theorem
  Erdos44Quantitative.erdos_44_density_one_of_card_le_two` → **accepted**, axioms
  `[propext, Classical.choice, Quot.sound]`, zero errors
  (`verify/lean_report_density_one.json`; `verify/lean_report.json` is the gate report for the
  manifest headline).
- The original theorem `erdos_44_one_div_sqrt_two` remains in the same file and still compiles
  under the same check (zero `sorry`, zero `native_decide`).
- `verify/check.py` now also independently reconstructs the modular translate construction for
  concrete witnesses (`A = {1,4}, p = 211, N = 10, ε = 1/10`; `A = {1,9}`; singleton; empty),
  verifies Sidon/range/cardinality and checks `(1−ε)√M ≤ |A∪B|` by exact rational squaring;
  the new negative control `density_one_budget_rejected` fires (`verify/report.json`).

## Proof Overview for the `1/√2` Theorem (`lean/Erdos44.lean`, original section)

**1. Bose–Chowla Sidon block (`exists_sidon_finset`).**
Let $p$ be prime and $K = \mathrm{GF}(p^2)$ (Mathlib `GaloisField p 2`), whose unit group
$K^\times$ is cyclic of order $p^2-1$; pick a generator $\theta$. The image of
$\mathbb{F}_p$ in $K$ is the set of scalars, and $\theta$ is not a scalar (its
multiplicative order $p^2-1$ exceeds $p-1$). For each of the $p$ scalars $x\in\mathbb{F}_p$,
the element $\theta+x$ is nonzero, so there is a unique exponent $a\in[0,p^2-2]$ with
$\theta^a=\theta+x$. Define
$B = \{a\in[0,p^2-2] : \theta^a-\theta \text{ is a scalar}\}$; then $|B|=p$ and
$B\subseteq[0,p^2-2]$. The key four-point lemma: if $\theta^{a_1}\theta^{a_2}
=\theta^{a_3}\theta^{a_4}$, write $\theta^{a_i}=\theta+x_i$ with scalars $x_i$; expanding
$(\theta+x_1)(\theta+x_2)=(\theta+x_3)(\theta+x_4)$ in the basis $\{1,\theta\}$ of the
2-dimensional $\mathbb{F}_p$-space $K$ yields $x_1+x_2=x_3+x_4$ and $x_1x_2=x_3x_4$, so
$\{x_1,x_2\}=\{x_3,x_4\}$ and hence $\{a_1,a_2\}=\{a_3,a_4\}$ as unordered pairs (equal
sums in $[0,p^2-2]$ are equal as integers). Thus $B$ is Sidon as a set of integers.
Formalized via `bcSet`, `bcSet_card`, `bcSet_lt`, `four_point`, `bcSet_sidon`.

**2. Separated-block extension (`extend_separated`).**
Given Sidon $A\subseteq[1,N]$ and Sidon $S\subseteq[0,L]$, put $t=L+3N+2$, $B_0=t+S$, and
keep only those $b\in B_0$ such that no other $b'\in B_0$ has
$|b-b'|\in D(A)$ (the positive differences of $A$) and no $b'\in B_0$ has
$b+b'\in \Sigma(A)$ (the pair sums of $A$, including doubles). Let this survivor set be $B$.
- *Range and separation:* $t>2N$ and $t>N+L$ (since $N\ge0$); every $b\in B$ lies in
  $[N+1,\,t+L]=[N+1,\,2L+3N+2]$.
- *$A\cup B$ is Sidon:* a 16-case analysis (`isSidon_union_of_separated`) on the types
  (A/B) of $i_1,j_1,i_2,j_2$ with $i_1+i_2=j_1+j_2$. Cases with both sides in $A$ or both
  in $B$ follow from Sidon; mixed cases either violate the separation inequalities (if one
  side is a sum of two $A$-elements and the other involves large $B$-elements) or directly
  contradict the deletion condition via the difference/sum uniqueness in a Sidon set
  (`sidon_diff_unique`, `sidon_sum_unique`).
- *Cardinality:* every deleted element of $B_0\setminus B$ is an endpoint of a pair
  $(b,b')$ with $b<b'$ and $b'-b\in D(A)$ (tracked by `Pdiff`) or with $b\le b'$ and
  $b+b'\in\Sigma(A)$ (tracked by `Psum`). On each of `Pdiff` and `Psum`, the respective
  map $(b,b')\mapsto b'-b$ or $(b,b')\mapsto b+b'$ is injective because $B_0$ is Sidon;
  hence $|Pdiff|\le|D(A)|\le|A|^2$ and $|Psum|\le|\Sigma(A)|\le|A|^2$. Since
  $|B_0\setminus B|\le 2|Pdiff|+2|Psum|$, we get $|B|\ge|S|-4|A|^2$.

**3. Analytic conclusion (`erdos_44_one_div_sqrt_two`).**
Fix $N\ge1$, $A\subseteq[1,N]$ Sidon and $\varepsilon>0$. Choose a prime
$p>8N^2/\varepsilon$ by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul` applied
to $n=\max(...)+1$, with $p\le2n$). Take the Bose–Chowla block $S$ for this $p$ and set
$L=p^2-2$; then $S\subseteq[0,L]$. Apply `extend_separated` to get $B$ with $M=2L+3N+2
=2p^2+3N-2$ and $|A\cup B|\ge p-4N^2$. Since $M\le2p^2+3N$, $\sqrt M\le\sqrt{2p^2+3N}$ and
(using `sqrt_quad_le`)
$$\frac1{\sqrt2}\sqrt M \le \sqrt{p^2+\frac{3N}{2}}
\le p+\frac{3N}{4p}\le p+4N^2.$$
Since $\sqrt M\ge p$ (as $M\ge p^2$), $\varepsilon\sqrt M\ge\varepsilon p>8N^2$. Therefore
$$(1/\sqrt2-\varepsilon)\sqrt M
\le p+4N^2-8N^2=p-4N^2\le |A\cup B|.$$
All inequalities are formalized in Lean with `nlinarith`/`linarith` and exact casts.

## Gate 2 Computation & Independent Checks
- **Gate 2 experiment** (`experiments/separated_block.py`, output in
  `experiments/separated_block_output.txt`): exact integer implementation of Bose–Chowla,
  Erdős–Turán and Singer sets and of the separated-block construction. For the fixed seed
  $A=\{1,2,4,8,13\}$ with Bose–Chowla blocks: density $0.6738$ ($p=101$), $0.6966$
  ($p=257$), $0.7037$ ($p=1009$) $\to 1/\sqrt2=0.7071$; with Erdős–Turán blocks the density
  tends to $1/2$, as predicted. All tested extensions were Sidon.
- **Mechanical Lean oracle:** `tools/check_lean.sh --file problems/erdos-44/lean/Erdos44.lean
  --theorem Erdos44Quantitative.erdos_44_density_one_of_card_le_two` → `verdict: accepted`,
  `axioms: [propext, Classical.choice, Quot.sound]`, `error_lines: []`
  (`verify/lean_report.json` and `verify/lean_report_density_one.json`); the previous theorem
  `erdos_44_one_div_sqrt_two` in the same file also passes the same audit
  (`verify/lean_report_sqrt_two.json`). Static lint: no `sorry`, `admit`, `native_decide`,
  `implemented_by`, `extern`, custom `axiom`, `unsafe`, or debug options.
- **Independent Python checker** (`verify/check.py`, standard library only, exact
  integer/Fraction arithmetic, written from scratch, imports nothing from `experiments/`):
  `python3 verify/check.py --self-test && python3 verify/check.py --verify` →
  `verdict: accepted` (`verify/report.json`).
  - *Positive controls:* independent $\mathbb{F}_p[x]/(x^2-d)$ implementation of
    Bose–Chowla for primes $3\le p\le101$, plus $257$ in `--verify`; checks $|S|=p$,
    $S\subseteq[0,p^2-2]$, Sidon; separated-block extensions for concrete prefixes
    ($\{1\}$, $\{1,3\}$, $\{1,2,4,8,13\}$, an 8-element greedy Sidon set) satisfy
    $A\cup B$ Sidon, range, and $|S|\le|B|+4|A|^2$; exact rational-square decision of
    $(1/\sqrt2-\varepsilon)\sqrt M\le K$ for the concrete witness $N=1$, $A=\{1\}$,
    $\varepsilon=1/10$, $p=83$ (which satisfies the Lean hypothesis $p>8N^2/\varepsilon$):
    $M=13779$, $|A\cup B|=84$, proof bound $K=79$; and for the $N=13$ prefix at $p=101$ with
    $\varepsilon=1/8$; and for the proof chain $N=13$, $\varepsilon=1/2$, $p=3001>2704$.
    For the density-one update: modular-translate witnesses for $A=\{1,4\}$ and $\{1,9\}$
    ($p=211$, $N=10$, $\varepsilon=1/10$), singleton $\{7\}$ and empty $A$ ($p=83$), with
    exact verification of $A\cup B$ Sidon, range, and $(1-\varepsilon)\sqrt M\le|A\cup B|$.
  - *Negative controls (all rejected):* corrupted Bose–Chowla set with a duplicate entry;
    non-Sidon prefix $\{1,2,3\}$; undeleted translated block $B_0$ (not Sidon); too-small
    shift $t=N+1$; insufficient density budget (including a density-one budget one short of
    the threshold); composite modulus passed to Bose–Chowla.
  - *Independent recomputation:* separate GF($p^2$) implementation, brute-force Sidon
    enumeration, and exact `Fraction` squaring for the final density inequality (no
    floating point in any decision).

## References (All Opened & Verified; full audit in `LITERATURE.md`)
1. `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/44.lean` and
   `FormalConjecturesForMathlib/Combinatorics/Basic.lean` (`IsSidon`), commit `9097e2f9`
   (upstream statement copied in `lean/UPSTREAM_44.lean`).
2. J. Singer, *A theorem in finite projective geometry and some applications to number
   theory*, Trans. Amer. Math. Soc. 43 (1938) 377–385.
3. B. Alexeev, D. G. Mixon, *Forbidden Sidon subsets of perfect difference sets, featuring a
   human-assisted proof*, arXiv:2510.19804 (v2 2026-01-16).
4. J. Balogh, Z. Füredi, S. Roy, *An upper bound on the size of Sidon sets*,
   arXiv:2103.15850 (2021).
5. S. Eberhard, F. Manners, *The apparent structure of dense Sidon sets*,
   arXiv:2107.05744.
6. Javi Lopez, EPD submission `x3657u` (2026-12-25, PARTIAL; repo and companion paper) and
   the EPD live write-up `https://erdosproblemaday.com/day/44-sidon-density-completion`:
   fixed-prefix density $>1/\sqrt2$ (for $k=4$, $25/24-5/(8e)\approx0.81174$); obstruction
   results for the five Desarguesian families.
7. `https://erdosproblems.com/44` and `https://erdosproblemaday.com/problem/44` (live
   status checked 2027-01-01: OPEN, 2 attempts, no verified solution).

## What This Note Does Not Claim
- No solution or disproof of Erdős Problem #44: the coefficient $1/\sqrt2$ is far from the
  required $1-\varepsilon$.
- No new mathematical idea, no priority, and no improvement over the known partial frontier;
  the Bose–Chowla construction and the separated-block completion are folklore, and Javi
  Lopez's 2026-12-25 PARTIAL already gives density $>1/\sqrt2$ for fixed prefixes.
- No claim of human independent verification; the proof is machine-checked by Lean 4 and
  audited by an independent Python checker and blind AI reviews.

## AI & Verification Disclosure
- **Author/executor:** DeepSeek V4.1 Flash (`opencode-go/deepseek-v4.1-flash`) in the
  OpenCode harness carried out Gate 1–3 (literature audit, experiment
  `experiments/separated_block.py`, blueprint), wrote the Lean 4 proof
  (`lean/Erdos44.lean`), the independent Python checker (`verify/check.py`), and this
  write-up. No step of the mathematics was done by Gemini Neon in this bundle.
- **Blind reviews:** DeepSeek Flash via `omp` (`reviews/adversarial_omp.md`) and a cold
  subagent running DeepSeek V4.1 Flash (`reviews/adversarial_neon.md`; the filename follows
  the pipeline convention, the reviewer is not Gemini Neon). Both received only the
  statement, write-up, and artifacts, re-ran the Lean check and the Python checker, and
  ended with `VERDICT: PASS`, `OPEN_OBJECTIONS: 0` after the recorded round(s).
- **Mechanical verification executed:** `tools/check_lean.sh` (Lean 4 kernel, zero `sorry`,
  zero `native_decide`, axioms $\subseteq$ {propext, Classical.choice, Quot.sound}),
  `verify/check.py --self-test` and `--verify` (standard-library Python, exact arithmetic,
  positive and negative controls), and `tools/verify_gate.py` (12/12 checks PASS).
- Submitted by Javier Altez, who authorized the work; no independent human mathematical
  verification is claimed.
