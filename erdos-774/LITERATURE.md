# Gate 1 Literature & Statement Fidelity Audit — Erdős Problem #774

**Target:** Erdős Problem #774 (Alon–Erdős 1985; Erdős 1992)
**Date:** 2027-01-02
**Decision:** GATE1_DECISION: PROCEED
**Claim type:** `solved` (affirmative answer; all mathematical priority belongs to the prior authors credited below — this bundle is an integrated kernel verification and digest, not a priority claim)

## 1. Exact statement and upstream fidelity

Pinned upstream file: `FormalConjectures/ErdosProblems/774.lean` at
`google-deepmind/formal-conjectures` commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(local copy `lean/UPSTREAM_774.lean`, SHA-256
`4c214a264d1f9fe57662e4f7ef29aad6341e5c5e0703629b4b39ccf2d8514ed8`).

Definitions and target:

```lean
def Set.IsDissociated (A : Set ℕ) : Prop :=
  { S : Finset ℕ | (S : Set ℕ) ⊆ A }.InjOn fun S ↦ ∑ n ∈ S, n

def Set.IsProportionatelyDissociated (A : Set ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∀ (B : Finset ℕ), (B : Set ℕ) ⊆ A →
    ∃ S ⊆ B, #S ≥ c * #B ∧ (S : Set ℕ).IsDissociated

theorem erdos_774 : ∀ (A : Set ℕ), A.Infinite → A.IsProportionatelyDissociated →
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T
```

Meaning: if an infinite $A\subseteq\mathbb N$ has a single $c>0$ such that every
finite $B\subseteq A$ contains a dissociated subset of size at least $c|B|$, then
$A$ is a finite union of dissociated sets. A set is dissociated if distinct finite
subsets have distinct sums (equivalently no nontrivial signed relation with
coefficients in $\{-1,0,1\}$). The answer is **yes**.

### Fidelity audit
- `Proof774.lean` imports the exact pinned module
  `FormalConjectures.ErdosProblems.«774»` and ends with
  `theorem OMA.solution : type_of% @Erdos774.erdos_774`.
- `tools/check_lean.sh` was run with `--upstream-import
  FormalConjectures.ErdosProblems.«774»` and `--upstream-decl
  Erdos774.erdos_774`; the exact type comparison succeeded.
- The statement does not exploit a loophole: a singleton `{0}` is not dissociated
  because `∅` and `{0}` have the same sum, matching the source convention; parts
  `T` may overlap and need not be disjoint, and `T.Finite` is the intended finite
  union. For finite $A$ the theorem is extended by the same argument; infinitude
  is retained as in the upstream target.
- No formalization loophole found.

## 2. Status and prior-art audit (checked 2027-01-02)

- `teorth/erdosproblems` and the catalog still list #774 as `open`
  (last status update 2025-08-31), with 0 catalogued EPD reader submissions.
- The pinned Formal Conjectures file still has `sorry` for `erdos_774`.
- `erdosproblems.com/774` was edited on 2026-12-20 and now has a "Recent
  developments" note linking the Conjectures.io formalisation claiming a positive
  answer, while the community catalog/status still records the problem open.
- EPD page `erdosproblemaday.com/problem/774` still displays the upstream
  `OPEN` chip; its single listed site attempt is the July 2026 working report
  reducing the question to the uniform finite bound $C(\delta)<\infty$, with no
  reader submission or closed claim at audit time.

### Prior mathematical proofs (all explicitly credited)
1. **Mark Lewko (13 December 2026).** Repository `mrklwk/sidon-decomposition`
   commit `da9acc7e8752b9d75def28d6ed71bece592f771b` proves the uniform partition
   theorem for arbitrary abelian groups (Lean entry point `Sidon.partition` in
   `Solution.lean`). This covers the integer case.
2. **JenW1N (approved 15 December 2026).** Conjectures.io result
   `697cba67-ca9f-4e38-9825-f3785e92c738` records an affirmative Lean proof for
   the integer problem, with an explicit uniform coloring bound depending on the
   extraction fraction $c$. The record is submitted under the handle JenW1N;
   the Conjectures.io ledger and Erdős Ledger name Jensen Kohlmeyer, Liam Kruer,
   Will Howe and Grant Huffman.
3. **Tanmay Patil with OpenAI Codex (20 December 2026).** Independent proof and
   single-file Lean formalization in
   `TanmayPatil-1/math-research-records`, `records/erdos-774-complete/Proof774.lean`
   at commit `e991b2c661fb9720bde980c49e805ea547a5e820` (file SHA-256
   `4b47f82ec04811791765199b477ccf502222097bdbe641a3fd60dcc0659d9080`).
   Its README credits JenW1N's earlier result; the archive's 22 December
   comparison note separately credits both JenW1N and Mark Lewko and claims no
   priority.

### Novelty / honesty
This bundle makes **no new mathematical or priority claim**. Its contribution is
an independently reproducible kernel verification of the exact pinned
`Erdos774` target through the third independent Lean proof, plus an exact
finite sanity check of the classical Grow–Whicher obstruction, a human digest,
blind adversarial reviews, and preparation for publication and submission.
Because the community files and EPD page still show the problem open with the
Lean target missing, preparing
the complete formal solution closes the tracked statement while crediting all
prior authors.

GATE1_DECISION: PROCEED
