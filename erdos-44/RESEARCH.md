# Gate 2 computation + Gate 3 blueprint — Erdős Problem #44

**Decision:** Gate 1 `PROCEED` (`LITERATURE.md`). **Target contribution:** a Lean 4 kernel-verified
*partial*: the separated-block extension bound with the folklore constant $1/\sqrt2$:

> For every $N \ge 1$, every Sidon $A \subseteq [1,N]$ and every $\varepsilon > 0$ there exist
> $M > N$ and $B \subseteq [N+1,M]$ with $A \cup B$ Sidon and
> $\;(1/\sqrt2 - \varepsilon)\sqrt M \le |A \cup B|$.

This is **not** a solution of #44 (the open core is density -> 1, i.e. every $\varepsilon$ below
$1$; pre-existing partials already reach $c > 1/\sqrt2$ for fixed prefixes, and the site
write-up records structural obstructions). Positioning: formal verification of a known
folklore partial (see `LITERATURE.md` §2), not a new idea.

## 1. Gate 2 — computational verification (`experiments/separated_block.py`, output in `separated_block_output.txt`)

All arithmetic is exact integer arithmetic.

* **Bose–Chowla sets** $S_p \subset [0,p^2-2]$, $|S_p| = p$, Sidon, for primes $p \le 31$
  (verified by direct Sidon test): density $|S_p|/\sqrt{p^2-1} \to 1$ ($1.0005$ at $p=31$).
* **Erdős–Turán sets** $E_p = \{2pk + (k^2 \bmod p)\}$, size $p$, Sidon, density $\to 1/\sqrt2$.
* **Separated-block extension** $B_0 = t + S$, $t = \max(L+N+1,\,2N+1)$ ($L = \max S$),
  delete both endpoints of every pair $\{b,b'\} \subset B_0$ with $|b-b'| \in D(A)$ or
  $b+b' \in \Sigma(A)$:
  - all tested outputs are Sidon (never a counterexample in 4 seeds × 9 blocks);
  - fixed seed `alexeev-mixon` ($N=13$) with Bose–Chowla: density $0.6738$ ($p=101$),
    $0.6966$ ($p=257$), $0.7037$ ($p=1009$) $\to 1/\sqrt2 = 0.7071$;
  - recovered density $0.4129 \to 0.5360 \to 0.6546$ for the $N=130$ minimizer ($4|A|^2$-budget
    is large relative to $p=1009$, converging as $p \to \infty$);
  - with Erdős–Turán blocks: $0.5662 \to 0.5281 \to 0.5072 \to 1/2$ (as predicted: ET has
    density $1/\sqrt2$ in its span, the separated block costs another $\sqrt2$).

## 2. Gate 3 — AND-OR proof DAG (all nodes (a) elementary, target Lean 4)

**Lemma A (Bose–Chowla, `bose_chowla`).** For every prime $p$ there is $S \subseteq [0,p^2-2]$
with $|S| = p$ that is Sidon in $\mathbb Z$.

* A1: $K := $ `GaloisField p 2` is a field of cardinality $p^2$ (Mathlib: `GaloisField` is a
  `Field`, `Finite`, `CharP`; `finrank (ZMod p) = 2`, `Module.card_eq_pow_finrank`).
* A2: $K^\times$ is cyclic (Mathlib: `IsCyclic` instance for units of a finite integral domain,
  `RingTheory/IntegralDomain.lean`), pick a generator $\theta$ of order $p^2-1$.
* A3: the image $F := \mathrm{range}(\mathrm{algebraMap}(\mathbb Z/p \to K))$ has size $p$ and is
  a subfield; $\theta \notin F$ (order $p^2-1$ vs $p-1$), so $\theta + x \ne 0$ for $x \in F$.
* A4: $\theta + x \in K^\times = \langle\theta\rangle$, so $x \mapsto \log_\theta(\theta+x)$
  is a bijection $F \to B := \{a \in [0,p^2-2] : \theta^a - \theta \in F\}$, $|B| = p$.
* A5: $B$ is Sidon mod $p^2-1$: $\theta^{a_1}\theta^{a_2} = \theta^{a_3}\theta^{a_4}$ gives
  $(\theta+x_1)(\theta+x_2) = (\theta+x_3)(\theta+x_4)$ with $x_i \in F$; expanding in the basis
  $\{1,\theta\}$ of the 2-dim $F$-space $K$: $x_1+x_2 = x_3+x_4$ and $x_1x_2 = x_3x_4$
  $\Rightarrow \{x_1,x_2\}=\{x_3,x_4\} \Rightarrow \{a_1,a_2\} \equiv \{a_3,a_4\}$
  (mod $p^2-1$) $\Rightarrow$ equal as multisets of canonical reps in $[0,p^2-2]$.
  Hence $B$, as a set of integers, is Sidon.

**Lemma B (separated-block extension, `extend_separated`).** Let $A \subseteq [1,N]$ Sidon,
$S \subseteq [0,L]$ Sidon. Put $t := L+3N+2$, $B_0 := t + S$,
$$B := \{b \in B_0 : (\forall b' \in B_0,\ b' \ne b \to |b-b'| \notin D(A)) \wedge
(\forall b' \in B_0,\ b+b' \notin \Sigma(A))\}$$
with $D(A)$ the positive differences and $\Sigma(A)$ the pair sums (incl. doubles) of $A$.
Then $A \cup B$ is Sidon, $B \subseteq [N+1, M]$ with $M := t + L = 2L+3N+2$, and
$|B| \ge |S| - 4N^2$ (indeed $|S|-4|A|^2$).

* B1 (count): $|D(A)| \le |A|^2$, $|\Sigma(A)| \le |A|^2$; in a Sidon set $B_0$ each
  difference and each pair sum occurs for at most one unordered pair; every removed element is
  an endpoint of a bad pair; hence $|B_0 \setminus B| \le 2(|D|+|\Sigma|) \le 4N^2$.
* B2 (separation): $t > 2N \ge a + a'$ and $t - L > N \ge a$.
* B3 (case analysis for $x+y = x'+y'$ in $A\cup B$): AA and BB by Sidon; AB by B1 (difference);
  AA vs BB by B1 (sum); 3A+1B: $b = a+a'-a'' \le 2N < t \le b$, impossible; 1A+3B:
  $a = b'+b''-b \ge t - L > N \ge a$, impossible.

**Lemma C (asymptotics).** For fixed $A \subseteq [1,N]$, $\varepsilon>0$: choose a prime
$p \ge P(N,\varepsilon)$ (Bertrand: `Nat.exists_prime_lt_and_le_two_mul`, iterate to get
arbitrarily large primes). With $S = S_p$ ($L = p^2-2$):
$M = 2L+3N+2 = 2p^2+3N-2 \le 2p^2+3N$ and $|A\cup B| \ge p - 4N^2$; choosing
$p > 8N^2/\varepsilon$ (Bertrand) gives
$\frac{p-4N^2}{\sqrt{2p^2+3N}} \ge \frac1{\sqrt2} - \varepsilon$
(`Real.sqrt` bounds, `sqrt_quad_le`, `nlinarith`).

**Final theorem (formal target):** `erdos_44_one_div_sqrt_two` — for all $A \subseteq [1,N]$
Sidon and $\varepsilon>0$ there are $M > N$ and $B \subseteq [N+1,M]$ with $A\cup B$ Sidon and
$(1/\sqrt2-\varepsilon)\sqrt M \le |A\cup B|$. (Optional corollary: same with
`1/2 - ε` from Erdős–Turán if Bose–Chowla is deferred.)

## 3. Feasibility notes for Lean 4 `/root/lts-lean/formal-conjectures` (Mathlib pin 9097e2f9)
- `Mathlib.FieldTheory.Finite.GaloisField`: `GaloisField p n` with `Field`, `Finite`, `CharP`,
  `Algebra (ZMod p)`; `finrank = n`; cardinality via `Module.card_eq_pow_finrank`.
- `IsCyclic` for `Kˣ`: `RingTheory/IntegralDomain.lean` line 144 (finite `Rˣ` of an integral
  domain), hence `IsCyclic.exists_generator`.
- Linear independence of `{1, θ}`: `finrank = 2` and `θ ∉ F` (else span `{1}` only).
- No external Singer Lean repo needed.
- Risk: length (~600–1200 lines of Lean); finite-field API details (`ZMod p` facts,
  `X^p^2 - X` splitting, `FiniteField` cardinality) need local exploration.


## 4. Gate 4 — formal verification record (2027-01-01)

- **Lean 4 file:** `lean/Erdos44.lean` (1395 lines, namespace `Erdos44Quantitative`,
  `IsSidon` imported from upstream `FormalConjecturesForMathlib.Combinatorics.Basic`).
- **Theorem proved:** `Erdos44Quantitative.erdos_44_one_div_sqrt_two` (exact target above,
  coefficient `1 / Real.sqrt 2`). Supporting: `exists_sidon_finset` (Bose–Chowla),
  `extend_separated` (separated block), `sqrt_quad_le`.
- **Mechanical oracle:** `tools/check_lean.sh --file problems/erdos-44/lean/Erdos44.lean
  --theorem Erdos44Quantitative.erdos_44_one_div_sqrt_two` → **accepted**, axioms
  `[propext, Classical.choice, Quot.sound]`, zero errors (`verify/lean_report.json`).
- **Independent checker:** `verify/check.py` (stdlib, exact arithmetic) →
  **accepted**, positive/negative controls and independent recomputation
  (`verify/report.json`).
- **Actual Lean constants:** `t = L + 3 * N + 2`, `M = 2 * L + 3 * N + 2` with `L = p^2 - 2`,
  deletion budget `4 * A.card ^ 2`, prime choice `p > 8*N^2/ε` via
  `Nat.exists_prime_lt_and_le_two_mul`.


## 5. Update 2027-01-01 — density one for prefixes of size ≤ 2 (Lean-verified)

- New theorem: `Erdos44Quantitative.erdos_44_density_one_of_card_le_two`
  (`lean/Erdos44.lean`, section `DensityOneSmall`, lines ~840–1395).
- Ingredients formalized:
  * `ModSidon V S`: pair sums distinct modulo `V`; `modSidon_to_isSidon` transfers to
    integer Sidon sets.
  * `bcSet_modSidon`: the Bose–Chowla set is Sidon mod `p²−1`.
  * `bcSet_diff_cover`: when `0 < d < p+1`, `d` occurs as a difference of two `bcSet`
    elements mod `p²−1` (via `pow_not_mem_range_of_not_dvd` + injective/surjective map
    `(x,y) ↦ x − g^d y` on the `p²`-element set `(ZMod p)²`).
  * `modSidon_shift`, `shiftMod_inj`, `card_shiftMod_of_lt`: translating a modular Sidon
    set preserves it and its cardinality.
  * `card_filter_le_of_modSidon`: at most `2N+1` elements of a modular Sidon set lie in
    `[0,N]` (inject distinct ordered differences into `[-N,N]`).
  * `shift_contains_pair`: alignment of a two-point prefix using a covered difference.
  * `exists_prime_density_one`: Bertrand prime `p > max((2N+1)/ε, 2N+2)`.
- Status: Lean 4 kernel accepted (`verify/lean_report_density_one.json`), axioms
  `[propext, Classical.choice, Quot.sound]`; checker extended and accepted
  (`verify/report.json`). The general `|A|` case remains open.
