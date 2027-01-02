# Erdős Problem #774 — Complete affirmative resolution (integrated Lean 4 verification)

## Statement
A finite set $E\subseteq\mathbb N$ is **dissociated** when all finite subsets of
$E$ have distinct sums, equivalently when there is no nonzero signed relation
$\sum_{x\in E} c_x x=0$ with coefficients $c_x\in\{-1,0,1\}$. An infinite set
$A\subseteq\mathbb N$ is **proportionately dissociated** when there is a fixed
$c>0$ such that every finite $B\subseteq A$ contains a dissociated
$S\subseteq B$ with $|S|\ge c|B|$.

**Erdős Problem #774 (Alon–Erdős):** Is every infinite proportionately
dissociated $A\subseteq\mathbb N$ the union of finitely many dissociated sets?

## Answer
**Yes.** Every such $A$ is a finite union of dissociated sets, with a bound on
the number of pieces depending only on the proportionality constant $c$.

The exact pinned formal declaration in
`FormalConjectures/ErdosProblems/774.lean` at commit `9097e2f9` is:
```lean
theorem erdos_774 : ∀ (A : Set ℕ), A.Infinite → A.IsProportionatelyDissociated →
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T
```
and it is proved in our checked file by
```lean
theorem OMA.solution : type_of% @Erdos774.erdos_774 := ...
```

## Attribution and nature of this contribution
This is a complete, kernel-checked resolution of all of #774, with all
mathematical credit to prior authors:

- **Mark Lewko** (13 December 2026), `mrklwk/sidon-decomposition` commit
  `da9acc7e8752b9d75def28d6ed71bece592f771b`: uniform partition theorem for
  arbitrary abelian groups, which covers the integer statement.
- **JenW1N** (approved 15 December 2026; Conjectures.io result
  `697cba67-ca9f-4e38-9825-f3785e92c738`): affirmative Lean proof for the integer
  problem with a uniform palette bound depending only on the extraction fraction.
  The record is under the handle JenW1N; the Conjectures.io ledger and Erdős
  Ledger name Jensen Kohlmeyer, Liam Kruer, Will Howe and Grant Huffman.
- **Tanmay Patil with OpenAI Codex** (20 December 2026),
  `TanmayPatil-1/math-research-records`, `records/erdos-774-complete/Proof774.lean`
  at commit `e991b2c661fb9720bde980c49e805ea547a5e820`: an independent,
  single-file Lean proof of the exact integer statement. Its README credits
  JenW1N's earlier result; the archive's 22 December comparison note separately
  credits both JenW1N and Mark Lewko and claims no priority. Our bundle credits
  all three prior authors explicitly.

**This bundle claims no new mathematical priority.** Its contribution is an
independent kernel/axiom audit of the complete single-file proof against the
pinned Formal Conjectures declaration, an exact finite sanity check of the
classical Grow–Whicher obstruction, a human-readable proof digest, blind
adversarial review, and preparation of the gate/publication/submission bundle.
The community database/EPD page still listed #774 open with no submitted solution
at audit time; publication and submission metadata are populated after the gate
by the repository scripts.

## Proof digest

### 1. Relations and finite obstruction
Cancel common elements from two distinct equal-sum subsets: one obtains two
disjoint finite sets with the same sum, i.e. a nontrivial relation
$\sum \varepsilon_i a_i=0$, $\varepsilon_i\in\{-1,0,1\}$. Thus every collision
contains a signed relation, and a set is dissociated iff it contains no support
of such a relation.

The main theorem reduces, by Rado's selection lemma / compactness, to a uniform
**finite** coloring bound: for each fixed $\delta>0$ there is $K=K(\delta)$ such
that every finite $F$ satisfying the proportional extraction property with
constant $\delta$ can be colored with $K$ colors, with each color class
dissociated. Passing to an infinite $A$ with extraction constant $\delta$ gives
the finite union.

### 2. Uniform finite estimate (structure of the verified proof)
Choose an integer $s=s(\delta)\ge8$ and put $b=s^4$. A color consists of a level
modulo $b$ together with a binary word of length $b$; the finite selection
machinery ensures every finite instance is colorable by the resulting palette.

- **H2 (fixed-profile counting, `DissPart.complete_count`).** Suppose a
  monochromatic signed relation survives. For each level $j$ let $m_j$ be the
  number of its vertices and pick a primary level $h$ maximizing $m_j/2^j$.
  A "bad word" is one admitting a list of relations with bounded primary volume
  and bounded bit error. Record signs, labels, frequencies, and the relevant error data
  (bitwise differences from the actual word at the primary level, and the
  proposed word label directly at secondary levels). If two assignments have the same record
  and agree outside a dissociated subset of the singleton vertices, compare the
  signed equations separately for each proposed word; terms outside that
  dissociated subset cancel, and moving opposite sides produces an equal-subset-
  sum collision that forces agreement on the subset too. Hence the record
  recovers all relevant words. Base-plus-occurrence costs and Kraft inequalities
  bound the fraction of bad words by $1/4$.
- **H1 (selection, `OddDegree.selection`).** Select level labels and bit words
  simultaneously. Candidate groups are weighted by a continuous greedy load in
  $[0,1]$; zero/full eligibility conditions force selected members to have
  positive weight and satisfy sign constraints. The finite selection principle
  is proved using ordered simplicial chains over $\mathbb F_2$ for a relative
  degree argument, a binary-tree concentration estimate, and rounding of the
  continuous loads. It supplies a single palette whose every profile admits a
  good assignment, completing H2/H1 and hence the finite coloring bound.
- **Infinite passage (`DissLift.partition` / Rado selection).** The color set is
  finite and uniform in the size of finite samples, so Rado's lemma yields a
  single global coloring of $A$; each color class contains no signed relation
  and is dissociated.

The separate Python sanity script below checks the classical finite
Grow–Whicher obstruction; the Lean file proves the general theorem.

## Independent finite sanity check (`experiments/sanity774.py`)
Using only Python's standard library and exact integers, we enumerate all
$2^{15}$ subsets of the Grow–Whicher set
$$E=\{3^j+kj:1\le j\le5,\ 0\le k\le2\}$$
and all subset-sum collisions. Results reproduced in `experiments/results.json`:
- $\alpha(E)=8$; every subset $F\subseteq E$ has a dissociated subset of size at
  least $|F|/2$ (minimum ratio exactly $1/2$);
- exactly $5$ eight-element subsets are dissociated;
- $E$ is **not** a union of two dissociated sets; its three columns $k=0,1,2$
  are dissociated and partition $E$, giving $\chi_d(E)=3$;
- negative control $\{1,2,3\}$ is correctly rejected ($1+2=3$).

This is a sanity check of the finite obstruction, not the general proof; the
general theorem is kernel-verified in Lean.

## Mechanical verification
- **Mode:** Lean 4 only (`manifest.json`: `verification_mode = "lean"`).
- **File:** `lean/Erdos774Solved.lean` (354,929 bytes; imports the exact upstream
  module; SHA-256 `4b47f82ec04811791765199b477ccf502222097bdbe641a3fd60dcc0659d9080`).
- **Theorem:** `OMA.solution`.
- **Exact-type bridge:** `tools/check_lean.sh` run with
  `--upstream-import 'FormalConjectures.ErdosProblems.«774»'` and
  `--upstream-decl 'Erdos774.erdos_774'`.
- **Result (`verify/lean_report.json`):** `verdict: accepted`, `reason: ok`,
  axioms exactly `[propext, Classical.choice, Quot.sound]`, zero error lines.
- Static hygiene scan: no `sorry`, `admit`, `native_decide`, custom `axiom`,
  `unsafe`, `implemented_by`, `extern`, or debug option.
- `UPSTREAM_774.lean` is byte-identical to the pinned FC file
  (SHA-256 `4c214a264d1f9fe57662e4f7ef29aad6341e5c5e0703629b4b39ccf2d8514ed8`).

## Prior-art and AI disclosure
- **Mathematical proofs:** Mark Lewko; JenW1N (Kohlmeyer–Kruer–Howe–Huffman); Tanmay Patil
  with OpenAI Codex. All are credited above; no priority is claimed by this
  bundle.
- **Assembly, fidelity audit, sanity experiment, digest, verification and
  submission orchestration:** DeepSeek V4.1 Flash (`opencode-go`) via OpenCode on
  2027-01-02.
- **Blind reviews:** two independent fresh-context subagent reviews (same model
  family, transparently disclosed in `reviews/`); the separate `omp` endpoint
  was unavailable with HTTP 429 during the previous session.
- No human referee has reviewed this bundle; the Lean kernel and exact-type /
  axiom audit are the mechanical oracle.
