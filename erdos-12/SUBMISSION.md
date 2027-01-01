# Erdős Problem #12 — Complete three-part resolution (integrated Lean 4 verification)

## Exact problem
Let $A\subseteq\mathbb N$ be infinite and have **Property P**: there are no three
distinct $a,b,c\in A$ with $a<b$, $a<c$, and $a\mid(b+c)$. (Equivalently, if
$a,b,c\in A$, $a\mid b+c$, $a<b$, and $a<c$, then $b=c$; equal larger summands are
permitted.) The three numbered questions of Erdős and Sárközy ask:

1. **(i)** Does there exist such an $A$ with
   $$\liminf_{N\to\infty}\frac{|A\cap\{1,\ldots,N\}|}{\sqrt N}>0?$$
2. **(ii)** Does there exist an absolute $c>0$ such that every such $A$ satisfies
   $|A\cap\{1,\ldots,N\}|<N^{1-c}$ for infinitely many $N$?
3. **(iii)** Is $\sum_{n\in A}1/n<\infty$ for every such $A$?

## Answers
**Yes, No, Yes.** All three statements are closed in one Lean 4 proof against the
exact pinned Formal Conjectures declarations (`FormalConjectures/ErdosProblems/12.lean`
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

## Attribution and nature of this contribution
The mathematics is prior work, and credit belongs to the original authors:

- **Parts (i) and (ii)** are the AlphaProof Nexus / Google DeepMind results of
  G. Tsoukalas, A. Kovsharov, S. Shirobokov et al., *Advancing mathematics research
  with AI-driven formal proof search*, Science 394 (2026), 234–239;
  arXiv:2605.22763v2. Released Lean sources:
  `google-deepmind/alphaproof-nexus-results`, files
  `APNOutputs/ErdosProblems/erdos_12.parts.i.lean` and `...parts.ii.lean`.
- **Part (iii), including a uniform reciprocal-sum bound**, is by
  W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer,
  *The three parts of Erdős Problem 12: counting functions and reciprocal sums*
  (5 November 2026; Hexagon `2611.00765v1`), repository
  `JENW1N/erdos12-proof` at commit `91e9d493ed79404a5e329a614fd29888d79dbfce`.
  Conjectures.io verified the Lean proof on 6 November 2026, approved the record on
  10 November 2026, and certified/paid it on 11 November 2026. FC PR #8654 was
  opened 29 November 2026 (after the pinned FC commit) and was still open on
  2027-01-01.

This bundle claims **no new mathematical priority**. It contributes: (a) a single
self-contained Lean 4 file combining attributed adaptations of parts (i)–(ii) with
the part-(iii) proof; (b) wrapper theorems restating the three exact pinned
upstream declarations; (c) a fresh Lean-kernel and axiom audit; (d) exact-arithmetic
small-scale sanity checks; and (e) a human-readable proof digest. The purpose is to
finish and mechanically verify the complete three-part statement while the
community database and pinned Formal Conjectures file still record part (iii) as
open.

## Proof outline (digest)

### Congruence-separation mechanism (parts i and ii)
Suppose finite blocks $B_0,B_1,\ldots$ are ordered with every element of $B_i$
smaller than every element of $B_j$ for $i<j$. Suppose distinct primes $q_j$ exist
with every element of $B_j$ congruent to $0\bmod q_j$ and to $1\bmod q_i$ for all
$i<j$. If each block lies in an interval $[L_j,U_j]$ with $2U_j<3L_j$, then
$A=\bigcup_jB_j$ has Property P:

- If $a\in B_i$ divides $b+c$ with $b,c>a$ and one of $b,c$ lies in a later block,
  then $b+c\equiv1$ or $2\pmod{q_i}$, whereas $q_i\mid a$, impossible for $q_i>2$.
- If both $b,c\in B_i$, then $2a<b+c\le2U_i<3L_i\le3a$, and the open interval
  $(2a,3a)$ contains no multiple of $a$, so $a\nmid b+c$.

### Part (i): positive square-root lower limit
Choose primes $q_0=5$ and $q_{j+1}\le2q_j+2$ (Bertrand). Set
$$K_j=729\prod_{i<j}q_i,\quad P_j=K_jq_j,\quad M_j=P_j^8,\quad
T_j=\left\lfloor\frac{P_{j+1}^4}{2}\right\rfloor.$$
Let $r_j\pmod{P_j}$ solve $r_j\equiv1\pmod{K_j}$ and $r_j\equiv0\pmod{q_j}$, and put
$$B_j=\{M_j+r_j+tP_j:0\le t<T_j\}.$$
After dropping finitely many initial blocks, $B_j\subset[M_j,(7/5)M_j]$, the scales
are separated because $M_{j+1}=M_jq_{j+1}^8$, and the congruence conditions above
hold. Since $T_j=\frac12\sqrt{M_{j+1}}+O(1)$, counting complete preceding blocks
gives a uniform positive lower bound $A(N)\ge c\sqrt N$ for large $N$ (the paper
records $c=1/3$). Thus the liminf is positive.

### Part (ii): no universal power saving
Fix $0<c<1$. Choose distinct odd primes $p_j\le2^{j+2}$, set
$Q_j=\prod_{i\le j}p_i$, choose $a\ge4$ with $ac\ge3$, put
$M_j=2^{a(j+2a)^2}$, and take the residue $s_j\pmod{Q_j}$ with $s_j\equiv0\pmod{p_j}$
and $s_j\equiv1\pmod{p_i}$ for $i<j$. Define
$$B_j=\{n\in[10M_j,14M_j]:n\equiv s_j\pmod{Q_j}\}.$$
The blocks are ordered and satisfy the congruence-separation hypotheses, so their
union $A_c$ has Property P. Counting the class modulo $Q_j$ and comparing its size
with $(14M_{j+1})^{1-c}$ gives, for the leading exponent,
$a(j+2a)^2-(j+2)^2-(1-c)a(j+1+2a)^2\sim(ac-1)j^2>0$. Hence
$|B_j|\ge(14M_{j+1})^{1-c}$ eventually, and therefore $|A_c\cap[1,N]|\ge N^{1-c}$
for all sufficiently large $N$. If a universal $c>0$ existed, apply the construction with
$c'=\min(c,1/2)$ (so $0<c'<1$); then $|A_{c'}\cap[1,N]|\ge N^{1-c'}\ge N^{1-c}$
for all large $N$, contradicting the required infinitely many strict inequalities.
The Lean proof performs exactly this reduction for arbitrary $c>0$.

### Part (iii): uniform reciprocal bound and convergence
Howe–Huffman–Kohlmeyer–Kruer prove the stronger uniform statement: there is an
absolute constant $C$ such that every finite or infinite set $B$ with Property P
satisfies
$$\sum_{a\in B}\frac1a\le C.$$
The argument proceeds by:

1. reducing finite Property-P sets to primitive sets (assigning each non-minimal
   element to a minimal divisor is injective by Property P, so each minimal $c$
   receives at most one assigned multiple, which is at least $2c$ and contributes
   at most $1/(2c)$; together with $1/c$ this gives the factor $3/2$);
2. separating the $2$-adic valuation and reducing to odd primitive sets;
3. controlling inherited congruence restrictions in separated blocks of rough
   integers via a sieve/restriction inequality (a direct proof of the needed
   Bera–Viswanadham-type restriction estimate is included in the proof);
4. expressing reciprocal sums through Mertens/prime-factor prefix weights and
   choosing the restriction rule so that a fixed uniform expected total weight
   results (earlier partial reductions by Plasma AI are credited in the paper);
5. applying monotone convergence to extend the finite uniform bound to every
   infinite Property-P set, giving `Summable (fun n : A => (1 / n : ℝ))`.

The formal proof in `lean/Erdos12Solved.lean` contains the complete embedded
proof closure (including the Euler–Maclaurin/Mertens and large-sieve components)
and proves `Erdos12AllParts.uniform_reciprocal_bound`, `Erdos12AllParts.part_iii`,
and the exact pinned statement `Erdos12.erdos_12.parts.iii`.

## Boolean combination and exact Lean endpoint
`Erdos12.erdos_12_all` has type
```lean
(∃ A : Set ℕ, Erdos12.IsGood A ∧
  0 < Filter.atTop.liminf
    (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ).sqrt)) ∧
(¬ ∃ c > 0, ∀ A : Set ℕ, Erdos12.IsGood A →
  {N : ℕ | (A ∩ Set.Icc 1 N).ncard < (N : ℝ) ^ (1 - c)}.Infinite) ∧
(∀ A : Set ℕ, Erdos12.IsGood A →
  Summable (fun n : A => (1 / n : ℝ)))
```
where `Erdos12.IsGood` is copied verbatim from the pinned upstream file. The three
individual wrapper theorems `Erdos12.erdos_12.parts.i`,
`Erdos12.erdos_12.parts.ii`, and `Erdos12.erdos_12.parts.iii` use the exact pinned
declaration names and are also proved.

## Mechanical verification
- Verification mode: **Lean 4 only** (`manifest.json`: `verification_mode: "lean"`).
- Environment: Lean `v4.35.0-rc2`, Mathlib revision
  `065356127b1dc0016f66b7283ce0ce2c4055aa55` (the toolchain used by the complete
  single-file proof source in `JENW1N/erdos12-proof`).
- Checked theorem: `Erdos12.erdos_12_all`.
- `tools/check_lean.sh` result stored at `verify/lean_report.json`:
  `verdict: accepted`, `reason: ok`, axioms exactly
  `[propext, Classical.choice, Quot.sound]`, zero error lines.
- Static hygiene scan: no `sorry`, `admit`, `native_decide`, custom `axiom`,
  `unsafe`, `implemented_by`, `extern`, or debug option in the proof file.
- Upstream statement file `lean/UPSTREAM_12.lean` SHA-256 matches pinned FC file.
- Sanity experiment (`experiments/sanity12.py`, exact integer arithmetic) verifies
  small congruence-separation examples (with positive and negative controls),
  exact CRT residues/capacities of the first five part-(i) blocks, and exact block
  counts/lower-bound checks for the first four part-(ii) blocks at $c=1/2$. Results
  are stored in `experiments/results.json`.

## Prior-art and AI disclosure
- **Mathematical authors of proof components:** as credited above — AlphaProof
  Nexus / Google DeepMind for parts (i)–(ii); Will Howe, Grant Huffman, Jensen
  Kohlmeyer and Liam Kruer for part (iii).
- **Assembly, statement audit, Digest, experiments, and verification orchestration:**
  DeepSeek V4.1 Flash (`opencode-go/deepseek-v4.1-flash`, OpenCode harness) on
  2027-01-01. Two independent cold subagents performed the blind adversarial reviews
  (same model family, transparently disclosed in `reviews/`; the separate
  `omp` endpoint returned HTTP 429 insufficient balance, so both reviews used
  fresh-context subagents).
- No human referee has reviewed this bundle; the Lean kernel and axiom audit are
  the mechanical oracle.
