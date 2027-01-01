# Gate 1 Literature & Statement Fidelity Audit — Erdős Problem #12

**Target:** Erdős Problem #12 (Erdős–Sárközy, Proc. London Math. Soc. (3) 21 (1970), 97–101; three numbered questions)
**Date:** 2027-01-01
**Decision:** GATE1_DECISION: PROCEED
**Claim type:** `solved` (all three numbered parts in the pinned upstream Formal Conjectures file; mathematical priority belongs to the prior authors cited below — this submission is an integrated, kernel-checked verification and complete human digest, not a new priority claim)

---

## 1. Exact problem statement & formalization fidelity

Pinned upstream file: `FormalConjectures/ErdosProblems/12.lean` at
`google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(local copy: `lean/UPSTREAM_12.lean`, SHA-256 `e17467df4195e082231c0e1e89bfcf7bc7744d2708e7c3afcec6cd4902c3b579`).

The three numbered questions are:

1. **Part (i).** Is there an infinite set $A\subseteq\mathbb N$ such that no distinct
   $a,b,c\in A$ satisfy $a\mid(b+c)$ with $a<b$ and $a<c$, and
   $$\liminf_{N\to\infty}\frac{|A\cap\{1,\dots,N\}|}{\sqrt N}>0?$$
   Answer: **Yes.**

2. **Part (ii).** Does there exist an absolute $c>0$ such that every such infinite
   $A$ has $|A\cap\{1,\dots,N\}|<N^{1-c}$ for infinitely many $N$?
   Answer: **No.**

3. **Part (iii).** Is it true that every such infinite $A$ has
   $\sum_{n\in A}1/n<\infty$?
   Answer: **Yes** (indeed with one absolute bound valid for all finite and infinite
   sets satisfying the condition).

The exact Lean 4 declarations at the pinned commit are:

```lean
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A), a ∣ b + c → a < b →
  a < c → b = c

theorem erdos_12.parts.i : ∃ (A : Set ℕ), IsGood A ∧
    (0 : ℝ) < Filter.atTop.liminf
      (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt)

theorem erdos_12.parts.ii : ¬ ∃ c > (0 : ℝ), ∀ (A : Set ℕ), IsGood A →
    {N : ℕ| (A ∩ Icc 1 N).ncard < (N : ℝ) ^ (1 - c)}.Infinite

theorem erdos_12.parts.iii :
    ∀ (A : Set ℕ), IsGood A → Summable (fun (n : A) ↦ (1 / n : ℝ))
```

### Fidelity / loophole audit

- **Distinctness and quantifiers.** `IsGood` quantifies over $a,b,c\in A$ with
  $a\mid b+c$, $a<b$, $a<c$, and concludes $b=c$; hence forbidden triples are
  exactly three distinct elements with the least dividing the sum of the two larger.
  Equal larger summands are allowed, as in the source formulation.
- **Zero convention.** Lean's $\mathbb N$ includes $0$. Since $0\mid m$ in Lean
  holds only for $m=0$ and $b,c>0$ in a forbidden triple, adding/removing $0$ does
  not alter `IsGood`; the counting set is intersected with `Icc 1 N`; and the $0$
  term of the reciprocal family is $1/0=0$ in Lean. The supplied proof is stated
  in the same $\mathbb N$ convention and is therefore not relying on a positive-only
  mismatch.
- **Strict inequalities.** Part (ii) asks for infinitely many $N$ with strict
  inequality `< (N:ℝ)^(1−c)`; negation is encoded correctly.
- **Full coverage.** The wrapper in `lean/Erdos12Solved.lean` proves each of the
  three declarations above verbatim in namespace `Erdos12` and their conjunction
  in `Erdos12.erdos_12_all`.
- **No loophole detected.**

---

## 2. Live status and prior-art audit (checked 2027-01-01)

### Community-catalog status
- `teorth/erdosproblems` / `data/catalog.json` lists #12 as `open` (status last
  updated 2025-08-31), with 0 catalogued reader submissions; the EPD page carries
  one site working attempt (partial), not a solution, and 0 verified full
  submissions at the start of this run.
- Pinned Formal Conjectures `12.lean` still has `sorry` proof placeholders on all
  three numbered parts (and on several variants); `parts.i` and `parts.ii` carry
  `research solved` metadata and external `formal_proof` links, while `parts.iii`
  is still categorized `research open`.
- EPD page `erdosproblemaday.com/problem/12` shows `OPEN` with no `SOLVED` claim
  and no `openlean`/`proved` chip at submission time.

### Prior mathematical results (all opened/verified from local checkouts + live sources)
1. **Parts (i) and (ii): AlphaProof Nexus / Google DeepMind.**
   G. Tsoukalas, A. Kovsharov, S. Shirobokov et al.,
   *Advancing mathematics research with AI-driven formal proof search*,
   Science 394 (2026), 234–239; arXiv:2605.22763v2.
   Released Lean files: `google-deepmind/alphaproof-nexus-results`
   (`APNOutputs/ErdosProblems/erdos_12.parts.i.lean`,
   `erdos_12.parts.ii.lean`, commit `0647711a71183c1ea492ad60860776617ce1ea88`).
   They prove positive liminf of $|A\cap[1,N]|/\sqrt N$ and the failure of a
   universal power saving. Their published Lean files are for the earlier
   `answer(True)`/`answer(False)` statement shape; the integrated source adapts
   them to the current direct statements.
2. **Part (iii): Howe, Huffman, Kohlmeyer and Kruer.**
   W. Howe, G. Huffman, J. Kohlmeyer, L. Kruer,
   *The three parts of Erdős Problem 12: counting functions and reciprocal sums*,
   manuscript dated 5 Nov 2026; Hexagon `2611.00765v1` (21 Nov 2026).
   Repository `JENW1N/erdos12-proof`, cloned at commit
   `91e9d493ed79404a5e329a614fd29888d79dbfce` (the exact copy compiled here is
   `Erdos12AllParts.lean`, SHA-256 `5e39f16891198564ecf64624f2be03d0a4eec942f72dda3018dc153471e2b0fb`).
   They prove an absolute bound $H(A)=\sum_{a\in A}1/a\le C$ for every
   Property-P set, and package all three parts in one Lean file.
   Conjectures.io verified the part-(iii) Lean proof on 6 Nov 2026, approved its
   record on 10 Nov 2026, and certified/paid it on 11 Nov 2026. FC PR #8654 was
   opened 29 Nov 2026 (after the pinned FC commit) and remained open on
   2027-01-01.
3. **Earlier context.** Erdős–Sárközy (1970) proved density zero for every
   infinite Property-P set and formulated the reciprocal-sum question;
   Schoen and Baier proved coprime variants; Plasma AI developed partial
   restrictions and congruence-control ingredients cited by Howe et al.
   None of these earlier results settled the full three-question statement before
   the two 2026 proofs above.

### Novelty assessment / honesty
- All mathematical theorems in this bundle are **prior results of the named authors**.
  Our contribution is the assembly of a single self-contained Lean 4 file that
  proves the exact three currently pinned `Erdos12` declarations and their
  conjunction, with an independent kernel check, axiom audit, small exact-arithmetic
  sanity checks, and a complete human-readable digest. No priority or new-theorem
  claim is made.
- Because no prior reader EPD submission exists and the pinned community files still mark
  `parts.iii` open, submitting the complete three-part formal verification closes
  the tracked problem while disclosing all attribution.

---

## 3. Gate 1 conclusion

Exact statement pinned, loopholes checked, prior authors/artifacts verified, and
all three parts closed by the mechanically checked Lean file. Prior-art disclosure
is explicit in `SUBMISSION.md` and `manifest.json`.

GATE1_DECISION: PROCEED
