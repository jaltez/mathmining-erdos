# Erdős Problem #859 — Complete refutation (integrated Lean 4 verification)

## Statement

For $t \ge 1$, let $d_t$ be the natural density of integers $n$ such that $t$ is
the sum of distinct positive divisors of $n$. Erdős Problem #859 asks whether
there exist constants $c_1,c_2>0$ with
\[
  d_t \sim \frac{c_1}{(\log t)^{c_2}} \qquad (t\to\infty).
\]

The pinned Formal Conjectures declaration
(`FormalConjectures/ErdosProblems/859.lean`, commit `9097e2f9`) is:
```lean
theorem erdos_859 :
    ∃ c₁ > 0, ∃ c₂ > (0 : ℝ), ∃ d : ℕ → ℝ,
      (∀ t > 0, (DivisorSumSet t).HasDensity (d t)) ∧
      (fun (t : ℕ) ↦ d t) ~[atTop]
        (fun t ↦ c₁ / Real.log t ^ c₂)
```
with `DivisorSumSet t = {n : ℕ | ∃ s ⊆ Nat.divisors n, t = ∑ i ∈ s, i}`.

## Answer

**No.** The formal conjecture is false, and this bundle verifies a Lean 4 proof
of its exact negation:
```lean
theorem Bounty.target : ¬ (type_of% @Erdos859.erdos_859)
```
Thus the checked theorem proves `¬ Erdos859.erdos_859`, not the affirmative
statement.

## Mathematical content

Kruer and Kohlmeyer prove the following two limits (Theorem 1.1), where
\[
  \delta = 1-\frac{1+\log\log 2}{\log 2}=0.0860713320\ldots :
\]
\[
  \liminf_{t\to\infty}\frac{-\log d_t}{\log\log t}=\delta,
  \qquad
  \lim_{t\to\infty}(\log t)^{\delta}d_t=0.
\]
If $d_t\sim c_1/(\log t)^{c_2}$ with $c_1,c_2>0$, then the first limit forces
$c_2=\delta$, after which the second would require
$(\log t)^\delta d_t\to c_1>0$, a contradiction. Hence no such positive
constants exist.

The formal proof establishes existence and positivity of the canonical density
(periodicity modulo $t!$), proves the analytic obstruction as an elementary
lemma, and then proves the two limits. The upper limit uses a Ford-type
divisor-interval bound with support/radical/powerful-part and dyadic
decompositions. The lower limit uses a tilted finite prime model, proper
divisor cubes, prime-pair enlargement of logarithmic support, practical seeds,
an adaptive high-prime window controlling small Fourier phases, bounded-
coefficient integer representations, and one application of Hölder's
inequality to transfer back to the original prime law. The final contradiction
is `Erdos859Verification.counterexample_of_estimates` applied to
`divisorDensity_log_rate_liminf` and
`divisorDensity_critical_scaled_tendsto_zero`.

## Attribution and nature of this contribution

All mathematics is prior work of **Liam Kruer and Jensen Kohlmeyer**,
*Divisor sums and a counterexample to Erdős problem 859* (manuscript dated
18 September 2026; expanded exposition through Conjectures.io 21 September
2026; Hexagon Math `2611.00776v1`). The paper discloses extensive assistance
from OpenAI's Codex in exploring the argument, developing the Lean
formalization, and drafting/checking the exposition. Their companion Lean
proof was Lean-verified by Conjectures.io on 18 September 2026 (review
approved 21 September 2026, certified 23 September 2026; record
`e060355f-a728-4b06-af11-6302b5780d19`) and made public in
`JENW1N/complete-math-solutions` on 10 October 2026. An independent
corpus review at `erdosproblems.ai` replayed and accepted the claim, and a
later Left to Solve file explicitly ports it with credit to Kruer and
Kohlmeyer.

**This bundle claims no new mathematical priority.** Its contribution is an
independent kernel/axiom verification against the currently pinned Formal
Conjectures declaration, a reproducible exact finite sanity computation, a
digest, blind adversarial reviews, and publication/submission preparation.
The EPD page still displays `OPEN` (last database update 2025-08-31) with two
reader submissions whose claim label is `PARTIAL` (one verdict `VERIFIED`,
one `PARTIAL`) and no complete refutation; the Formal Conjectures file still
has `sorry`. The community database (`teorth/erdosproblems`) still records the
problem open, and the erdosproblems.com curator listed the Conjectures.io
claim on 2026-09-27 without verifying it (the current erdosproblems.com page
no longer displays a status field).

## Mechanical verification

- **Mode:** Lean 4 only (`verification_mode = "lean"`).
- **File:** `lean/Erdos859Disproof.lean` (36,254 lines, 1,724,117 bytes;
  SHA-256 `f13c52c3231ba66a015a80d94801a4bf9e4beee77191e842a30d4b3162e8649e`).
- **Theorem:** `Bounty.target : ¬ (type_of% @Erdos859.erdos_859)`.
- **Upstream copy:** `lean/UPSTREAM_859.lean` (SHA-256
  `b5740250e9f4c57ebeed08646a67ba8fabe3f8d3b85449143e909b6b91da8698`) is the
  pinned Formal Conjectures 859 file at commit `9097e2f9`.
- **Kernel result** (`verify/lean_report.json`): `verdict: accepted`,
  `reason: ok`, axioms exactly
  `[propext, Classical.choice, Quot.sound]`, zero error lines. The proof uses
  no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, custom
  `axiom`, `unsafe`, or debug options. The axiom audit excludes `sorryAx`, so
  the upstream `sorry` placeholder is not used.
- **Adaptation transparency:** the starting source is
  `JENW1N/complete-math-solutions/proofs/Erdos859Counterexample.lean`
  (SHA-256 `bebc763e69acfecdbac6744e883eb44f26b560e11056c8d630201f01c4a112ee`).
  Non-mathematical changes: removed `import TaskSupport` (unsafe helper
  elaborator), replaced `fcTypeOfName% "Erdos859.erdos_859"` with Lean's
  built-in `type_of% @Erdos859.erdos_859`, removed trailing diagnostic
  `#print`/`#check` lines, and added an attribution/adaptation header comment.
  No proof step was changed. Because the theorem proves the negation, the
  exact upstream declaration appears inside the theorem statement itself;
  there is no positive-statement bridge by design.

## Exact finite sanity check

`experiments/sanity859.py` (pure Python standard library, exact
`fractions.Fraction`) computes $d_t$ by three independent exact methods for
small $t$: residue enumeration modulo $\operatorname{lcm}(1,\dots,t)$ up to
$t=14$, a capped prime-valuation product law up to $t=30$, and direct
enumeration over $1,\dots,t!$ up to $t=8$. All methods agree, all exact
densities satisfy $1/t!\le d_t\le1$, and both positive and negative controls
pass. First values: $d_1=1$, $d_2=1/2$, $d_3=2/3$, $d_4=1/2$, $d_5=7/15$,
$d_6=7/15$, $d_7=16/35$, $d_8=3/7$, $d_9=17/45$, $d_{10}=2/5$. Full results
are in `experiments/results.json`. This is a finite consistency check, not a
proof of the asymptotic theorem; the general theorem is kernel-verified in
Lean.

## Prior-art links

- Conjectures.io accepted result:
  https://conjectures.io/results/e060355f-a728-4b06-af11-6302b5780d19
- Paper and Lean proof repository (commit `8b9db1d8`):
  https://github.com/JENW1N/complete-math-solutions/tree/8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23
- Paper PDF:
  https://github.com/JENW1N/complete-math-solutions/blob/8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23/papers/erdos859-divisor-sums.pdf
- Hexagon Math exposition (labeled AI-generated/human-unchecked):
  https://hexagonmath.org/2611.00776v1
- Third-party claim review:
  https://erdosproblems.ai/wiki/problems/divisors/E0859/claims/2026_09_18_kruer_kohlmeyer
- Justin Sun Prize submission:
  https://github.com/TheJustinSunPrize/awards/pull/4904
- Left to Solve port/credit:
  https://lefttosolve.com/p/erdos-859

## AI and review disclosure

- **Mathematics:** Liam Kruer and Jensen Kohlmeyer, with OpenAI Codex
  assistance as disclosed in their paper; formal Lean proof by the same
  authors/submitter record `JenW1N`.
- **Independent adaptation, kernel verification, sanity checks, digest and
  submission preparation:** DeepSeek V4.1 Flash (`opencode-go`) via OpenCode
  on 2027-01-02.
- **Blind reviews:** two fresh-context subagent reviews (same model family,
  transparently disclosed in `reviews/`; the separate `omp` endpoint was not
  available). No human referee has reviewed this bundle; the Lean kernel and
  axiom audit are the mechanical oracle.
