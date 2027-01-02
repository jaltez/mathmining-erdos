# Research Log & Verification Blueprint — Erdős Problem #774

## Objective
Verify a complete Lean 4 proof of the affirmative answer to Erdős #774:

> Every infinite proportionately dissociated $A\subset\mathbb N$ is a finite union
> of dissociated sets.

Mathematical proofs are prior work by Mark Lewko (arbitrary abelian groups,
13 Dec 2026), JenW1N/Kohlmeyer–Kruer (integer case, approved 15 Dec 2026), and
Tanmay Patil with OpenAI Codex (independent Lean proof, 20 Dec 2026). This
bundle records independent kernel verification and an exact finite sanity check;
it claims no new mathematics.

## AND-OR sketch of the verified proof (Patil's formalization)
All items are `[a: Lean kernel-verified]`; the conceptual proof structure is:
1. **Signed relations.** Equal subset sums cancel to disjoint sides and become a
   nonzero integer relation with coefficients in $\{-1,0,1\}$. Dissociated = no
   such relation.
2. **Uniform finite coloring reduction (`DissLift.partition`).** Compactness/Rado
   selection plus a uniform finite estimate with palette size depending only on
   the extraction constant $c$ reduce the infinite statement to a finite coloring
   theorem: finite sets with proportional extraction admit a coloring whose
   color classes are dissociated.
3. **H2 fixed-profile counting (`DissPart.complete_count`).** For a color storing
   a level residue and a binary word of length $s^4$ (with $s=s(c)\ge8$), count
   words that admit a monochromatic relation. Record signs, labels, counts, and
   bit errors relative to the proposed common word; two records agreeing outside
   a dissociated subset of singleton vertices force agreement on that subset as
   well, by cancelling terms and comparing subset sums. Kraft inequalities bound
   the fraction of bad words.
4. **H1 selection (`OddDegree.selection`).** Select level labels and bit words
   simultaneously. A continuous greedy load over candidate groups is kept below
   threshold; the finite selection estimate uses an F2 degree/ordered-simplicial-
   chain argument, a binary-tree concentration estimate, and rounding of loads.
5. **Limit to infinite A.** Each finite subset receives a bounded number of
   colors uniformly; compactness/Rado selection yields a global finite coloring
   of $A$, and the color classes are the required dissociated sets.
6. **Exact endpoint.** `OMA.solution : type_of% @Erdos774.erdos_774` closes the
   pinned upstream theorem.

## Gate 2 finite sanity check (`experiments/sanity774.py`)
Pure exact-integer Python verifies the classical Grow–Whicher 15-point set
$E=\{3^j+kj:1\le j\le5,\ 0\le k\le2\}$:
- every subset $F\subseteq E$ has a dissociated subset of size at least
  $|F|/2$ (minimum ratio exactly $1/2$);
- $\alpha(E)=8$; exactly five 8-element subsets of $E$ are dissociated;
- $E$ is not a union of two dissociated sets; the three columns $k=0,1,2$ are
  dissociated and partition $E$, so $\chi_d(E)=3$;
- negative control: $\{1,2,3\}$ is rejected as non-dissociated ($1+2=3$).

This sanity check is finite evidence only; the general theorem is proved in Lean.

## Mechanical verification
- `tools/check_lean.sh` with `--upstream-import
  FormalConjectures.ErdosProblems.«774»` and `--upstream-decl
  Erdos774.erdos_774` accepts `OMA.solution`.
- Axioms: exactly `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`.
- Upstream copy SHA-256 `4c214a264d1f9fe57662e4f7ef29aad6341e5c5e0703629b4b39ccf2d8514ed8`
  equals the pinned FC file at commit `9097e2f9`.
