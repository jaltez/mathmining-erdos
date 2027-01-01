# Research Log & AND-OR Blueprint — Erdős Problem #12

## Objective
Close all three numbered parts of Erdős Problem #12 in the exact pinned
Formal Conjectures statement, with a single Lean 4 kernel-verified term and
standard axioms only. The mathematical proofs are prior work by AlphaProof
Nexus (parts i–ii) and Howe–Huffman–Kohlmeyer–Kruer (part iii); this log records
the integration, statement fidelity, and verification.

## Epistemic status legend
- (a) elementary-rigorous (or kernel-verified in Lean 4)
- (b) rigorous modulo a named verified theorem/import
- (c) plausible/unverified
- (d) computational only

## AND-OR Proof Blueprint (all items in `lean/Erdos12Solved.lean`)

1. **Statement-fidelity wrapper** `[a: Lean kernel-verified]`
   - `Erdos12.IsGood` copied verbatim from `UPSTREAM_12.lean` (commit 9097e2f).
   - `Erdos12.erdos_12.parts.i`, `.parts.ii`, `.parts.iii` use the exact upstream
     declaration names and state the exact three upstream propositions.
   - `erdos_12_all` is their conjunction.
   - `UPSTREAM_12.lean` is byte-identical to the pinned upstream file
     (SHA-256 `e17467...`).

2. **Part (i): positive square-root lower limit** `[a: Lean kernel-verified; prior work AlphaProof Nexus]`
   - Congruence-separation lemma for ordered blocks $B_j$: if elements of $B_j$
     are $0 \pmod{q_j}$ and $1 \pmod{q_i}$ for $i<j$, and each block lies in
     $[L_j,U_j]$ with $2U_j<3L_j$, then $\bigcup B_j$ has Property P.
   - Pick primes $q_{j+1}\le 2q_j+2$, set
     $K_j=729\prod_{i<j}q_i$, $P_j=K_jq_j$, $M_j=P_j^8$,
     $T_j=\lfloor P_{j+1}^4/2\rfloor$, and use CRT for $r_j\equiv1\pmod{K_j}$,
     $r_j\equiv0\pmod{q_j}$. Define
     $B_j=\{M_j+r_j+tP_j:0\le t<T_j\}$.
   - Counting blocks gives a uniform positive lower bound; the paper records
     $A(N)\ge \frac13\sqrt N$ for every sufficiently large $N$.
   - Lean endpoints: `Erdos12PriorI.target_theorem_0` and
     `Erdos12AllParts.part_i`.

3. **Part (ii): no universal power saving** `[a: Lean kernel-verified; prior work AlphaProof Nexus]`
   - For each $0<c<1$, choose distinct odd primes $p_j\le 2^{j+2}$,
     $Q_j=\prod_{i\le j}p_i$, $a\ge4$ with $ac\ge3$,
     $M_j=2^{a(j+2a)^2}$, and $B_j=\{10M_j\le n\le14M_j: n\equiv s_j\pmod{Q_j}\}$,
     where $s_j\equiv0\pmod{p_j}$ and $s_j\equiv1\pmod{p_i}$ for $i<j$.
   - Congruence separation gives Property P; block counting gives
     $|B_j|\ge(14M_{j+1})^{1-c}$ eventually, hence $A_c(N)\ge N^{1-c}$ for all
     large $N$. This contradicts any universal $c>0$.
   - Lean endpoints: `Erdos12PriorII.target_theorem_0` and
     `Erdos12AllParts.part_ii`.

4. **Part (iii): uniform reciprocal bound and convergence** `[a: Lean kernel-verified; prior work Howe–Huffman–Kohlmeyer–Kruer]`
   - Finite-to-infinite reduction: for any Property-P set $A$, it suffices to
     bound reciprocal sums of finite subsets uniformly.
   - Reduce to primitive sets: assign each non-minimal element to a minimal
     divisor. Property P makes this assignment injective, so each minimal $c$
     receives at most one assigned multiple, which is at least $2c$ and adds at
     most $1/(2c)$; together with $1/c$ this yields the factor $3/2$. Then
     separate odd/even $2$-adic parts.
   - Sieve/restriction estimate: separated blocks of rough numbers cannot retain
     too many inherited congruence restrictions; random prime-factor prefix
     weights and a restriction estimate for sifted integers control the expected
     total weight.
   - A universal constant $C$ bounds $\sum_{a\in A}1/a$ for every finite/infinite
     Property-P set; `Summable` for infinite $A$ follows by monotone convergence.
   - Lean endpoints: `Erdos12Proof.erdos_12_iii`,
     `Erdos12AllParts.uniform_reciprocal_bound`, and `Erdos12AllParts.part_iii`.

5. **Conjunction** `[a: Lean kernel-verified]`
   - `Erdos12AllParts.all_parts = ⟨part_i, part_ii, part_iii⟩`.
   - Wrapper `Erdos12.erdos_12_all` restates the three pinned FC statements and
     supplies that term.

## Gate 2 computational sanity checks
`experiments/sanity12.py` (exact integer arithmetic, stdlib only) verifies:
- residue/interval conditions of the congruence-separation lemma on a small
  three-block example, a positive control for Property P, and a negative control
  with a forbidden triple (`experiments/results.json`);
- exact CRT residues, capacities and interval-ratio checks for the first five
  blocks of the part (i) construction;
- exact block counts and lower-bound inequality for the first four blocks of the
  part (ii) construction at $c=1/2$.

These checks are sanity diagnostics only; the general proofs are Lemma-level
Lean kernel theorems, not extrapolations from the small table.

## Mechanical verification & audit
- `tools/check_lean.sh` (with the Lean 4.35.0-rc2/Mathlib-4.35 environment of
  `JENW1N/erdos12-proof`) accepts `Erdos12.erdos_12_all`.
- Axioms: exactly `[propext, Classical.choice, Quot.sound]`.
- Zero `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`.
- Statement fidelity: exact copy of `UPSTREAM_12.lean` hash verified.
