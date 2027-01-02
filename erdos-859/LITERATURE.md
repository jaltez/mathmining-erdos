# Gate 1 Literature & Statement Fidelity Audit — Erdős Problem #859

**Target:** Erdős Problem #859 (P. Erdős, 1970, equation (33))
**Date:** 2027-01-02
**Decision:** GATE1_DECISION: PROCEED
**Claim type:** `solved` — complete **refutation** (disproof) of the formal
asymptotic assertion. All mathematical priority belongs to the prior authors
credited below; this bundle is an integrated kernel verification and digest, not
a priority claim.

## 1. Exact statement and upstream fidelity

Pinned upstream file: `FormalConjectures/ErdosProblems/859.lean` at
`google-deepmind/formal-conjectures` commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (local copy
`lean/UPSTREAM_859.lean`, 2,669 bytes, SHA-256
`b5740250e9f4c57ebeed08646a67ba8fabe3f8d3b85449143e909b6b91da8698`).

Definitions and target (verbatim from the pinned file):

```lean
namespace Erdos859

def DivisorSumSet (t : ℕ) :=
  { n : ℕ | ∃ s ⊆ Nat.divisors n, t = ∑ i ∈ s, i }

open Asymptotics Filter

@[category research open, AMS 11]
theorem erdos_859 :
    ∃ c₁ > 0, ∃ c₂ > (0 : ℝ), ∃ d : ℕ → ℝ,
      (∀ t > 0, (DivisorSumSet t).HasDensity (d t)) ∧
      (fun (t : ℕ) ↦ d t) ~[atTop]
        (fun t ↦ c₁ / Real.log t ^ c₂) := by
  sorry
```

Informally: for $t\ge1$, let $d_t$ be the natural density of integers $n$ such
that $t$ is a sum of distinct positive divisors of $n$. The conjecture asserts
that there exist constants $c_1,c_2>0$ with $d_t\sim c_1/(\log t)^{c_2}$ as
$t\to\infty$. The answer is **No**.

The checked theorem in `lean/Erdos859Disproof.lean` has the literal type

```lean
theorem Bounty.target : ¬ (type_of% @Erdos859.erdos_859)
```

i.e. the exact negation of the pinned upstream declaration. The file was
compiled against the pinned module with Lean 4.33.1 and Mathlib revision of
that checkout. The companion repository's frozen reference copy of the
paper's upstream commit `8432eac998110a563e03df65a28c117e97c8c142` (recorded in
`references/PROVENANCE.json`) differs from the pinned commit only in the Lean
4.33.1 module header (`module`, `public import`, `@[expose] public section`);
the text of `DivisorSumSet` and `erdos_859` is identical. No statement-level
change was introduced.

### Fidelity audit and loopholes

- `Bounty.target` uses Lean's built-in `type_of%` on the exact upstream
  constant `Erdos859.erdos_859`; it does not restate or weaken the formula.
- Its proof is `Erdos859Verification.counterexample_of_estimates` applied to the
  two proved density limits; it never invokes the `sorry` placeholder
  `Erdos859.erdos_859` or either upstream `sorry` variant. The final
  `#print axioms` audit contains only `[propext, Classical.choice,
  Quot.sound]`, so `sorryAx` is absent.
- The formal statement's existential over `d` requiring `HasDensity (d t)`
  for every `t > 0` is the formal rendering of "let $d_t$ be the natural
  density". The proof constructs the actual canonical density
  `divisorDensity` (via periodicity modulo $t!$) and uses uniqueness of limits
  to identify any such `d` with it eventually. It does not exploit
  non-uniqueness of densities.
- `DivisorSumSet t` includes $n=0$ in $\mathbb N$, but natural density is
  insensitive to finitely many points; the density proof uses natural
  numbers with the standard filter `atTop` and is unaffected. The theorem
  establishes the canonical density's positivity and both asymptotic limits;
  it derives the contradiction exactly through the negation of the equivalence
  in the pinned statement.
- `~[atTop]` is the scoped Mathlib notation for
  `Asymptotics.IsEquivalent Filter.atTop`; no hidden hypothesis is implied.
- No formalization loophole was found.

## 2. Status and prior-art audit (checked 2027-01-02)

### Primary mathematical source

- **Liam Kruer and Jensen Kohlmeyer**, *Divisor sums and a counterexample to
  Erdős problem 859*, manuscript dated **18 September 2026**, 27 pp. PDF:
  `JENW1N/complete-math-solutions` at commit
  `8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23`,
  `papers/erdos859-divisor-sums.pdf` (244,745 bytes, SHA-256
  `b32a2b9999df492ca132f3f2e84cb93243b778cc39525ae2a0d8b205cc0dc127`).
  An expanded exposition was published through Conjectures.io on 21 September
  2026, and a TeX edition appears as Hexagon Math `2611.00776v1` (21 November
  2026), *Erdős problem 859: a refutation of the logarithmic density law*.
  The Hexagon edition labels itself AI-generated and human-unchecked; it is
  cited only as an exposition of the authors' manuscript, not as independent
  human refereeing.
- The paper's acknowledgments disclose extensive assistance from **OpenAI's
  Codex** in exploring the mathematical argument, developing/debugging the Lean
  formalization, and drafting/checking the exposition. The companion file
  inlines an Apache-2.0 prime-reciprocal estimate adapted from the PNT+
  project (commit `a5154676af9aa3095150ee410cdda80555aa0642`); its license is
  preserved in the proof file.

### Formal proof and acceptance records

- **Conjectures.io record**:
  `https://conjectures.io/results/e060355f-a728-4b06-af11-6302b5780d19`
  (submitter handle `JenW1N`): Lean Verified 18 September 2026, approved in
  review 21 September 2026, certified 23 September 2026. The record names the
  authors as Kruer and Kohlmeyer.
- **Public source repository**: `JENW1N/complete-math-solutions` commit
  `8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23` (public 10 October 2026). The
  repository is described as Jensen Kohlmeyer's public source edition of work
  coauthored with Liam Kruer.
  - `proofs/Erdos859Counterexample.lean`: 37,218 lines, 1,791,327 bytes,
    SHA-256 `bebc763e69acfecdbac6744e883eb44f26b560e11056c8d630201f01c4a112ee`;
    imports the pinned Erdős 859 module plus `TaskSupport.lean`. This is the
    starting point of our adapted file.
  - `accepted/erdos859.lean`: 36,197 lines, 1,721,167 bytes, SHA-256
    `c8011826d105daecca4de0f0a58cc4acd887eafd1a78a9e8c9095c399ca97aea`;
    the accepted proof body.
  - `Solutions/Erdos859.lean`: wrapper imported by the repository's build.
  - `verification/erdos859.json` and `erdos859.log`: upstream verification
    manifest/log added in the same repository's later archive commit
    `a624e9de77e0bd8868e7103f8b379f9dbd86b607` (10 October 2026); the JSON
    records `source_commit` `8b9db1d8` and Lean 4.33.1, and the log records
    the target axiom closure `[propext, Classical.choice, Quot.sound]`. The
    Formal Conjectures commit `8432eac9` is recorded in
    `references/PROVENANCE.json` and the frozen reference copy.
- **Independent corpus review**: `erdosproblems.ai` wiki page
  `problems/divisors/E0859` and claim page
  `claims/2026_09_18_kruer_kohlmeyer` record that the erdos.ai corpus rebuilt
  and replayed the file on its pinned toolchain (Lean v4.34.1) and a graded
  review of 29 November 2026 found the target to be the negative answer to the
  stated problem. This is a third-party confirmation, not an official EPD
  verdict.
- **Later port/formalization**: `lefttosolve2/open-math-agents` accepted PR
  `#398102` (contributor `@kent234535`, 29 December 2026; file
  `proofs/Erdos859.erdos_859.lean`, 8,849 lines in the merged file, shown as
  8,848 on the site page), with an independent review
  issue `#424301` (31 December 2026) and the accepted file header explicitly
  crediting it as ported from the Kruer–Kohlmeyer disproof. It is derivative
  work for the same target, not a separate mathematical priority.

### Current tracker status at audit time

- `teorth/erdosproblems` / catalog status entry: **open** (last status update
  2025-08-31). The erdosproblems.com page shows a proof-claim entry posted by
  the curator on 2026-09-27 to make the Conjectures.io claim known without
  verification; the community status remains open.
- `erdosproblemaday.com/problem/859`: displays the `OPEN` chip (community
  database updated 2025-08-31) with no `solved`/`disproved`/Lean-closed claim.
  Its two reader submissions are partial only: `49ycpt` (25 Dec 2026,
  PARTIAL, exact densities for $t\le360$) and `23hzeg` (26 Dec 2026, VERIFIED
  PARTIAL, exact finite counts for $t\le50$, $N\le10^6$). Its 28 July 2026
  working report is also partial.
- `data/catalog.json` entry 859: `status: open`, `palomar_entries: []`,
  `is_truly_open: true`, `mm_solved_verified: 0`, and an unverified
  `ai_claims_2026` pointer `2026_09_18_kruer_kohlmeyer`.
- The pinned `FormalConjectures/ErdosProblems/859.lean` still contains `sorry`
  for `erdos_859`.

### Novelty and honesty

This bundle makes **no new mathematical or priority claim**. Its contribution
is an independently reproducible kernel verification of the exact negation of
the pinned `Erdos859.erdos_859` target, starting from the Kruer–Kohlmeyer
proof, with an exact finite sanity computation, a human-readable digest, blind
adversarial reviews, and preparation for publication and submission. The
mathematical result is prior work by Kruer and Kohlmeyer (with Codex
assistance as disclosed in their paper); all records and tracking pages above
are credited transparently. The EPD page is still open and carries only
partial submissions, while the mathematical question is settled negatively by
the cited paper and kernel-checked proof.

GATE1_DECISION: PROCEED
