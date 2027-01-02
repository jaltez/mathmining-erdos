# Research Log & Verification Blueprint — Erdős Problem #859

## Objective

Verify the complete **refutation** of Erdős Problem #859: for the natural
density $d_t$ of integers $n$ for which $t$ is a sum of distinct positive
divisors of $n$, there are no constants $c_1,c_2>0$ with
$d_t \sim c_1/(\log t)^{c_2}$.

All mathematical credit belongs to **Liam Kruer and Jensen Kohlmeyer**,
*Divisor sums and a counterexample to Erdős problem 859* (18 September 2026),
prepared with extensive OpenAI Codex assistance as disclosed in the paper.
The associated Lean proof was Lean-verified by Conjectures.io on 18 September
2026 (review approved 21 September, certified 23 September 2026) and made
public in `JENW1N/complete-math-solutions` on 10 October 2026. This
bundle independently verifies the proof against the pinned Formal Conjectures
checkout, checks the finite density story, and claims no new priority.

## Gate 2 — finite sanity checks (`experiments/sanity859.py`)

Pure standard-library Python computes exact rational densities
$d_t$ for $t\le30$ by two independent exact methods, cross-checking a third
direct method:

1. **Residue enumeration modulo $L=\operatorname{lcm}(1,\dots,t)$.**
   Membership in `DivisorSumSet t` depends only on which integers $i\le t$
   divide $n$, hence only on $n\bmod L$. Subset sums are checked with an exact
   integer bitset. Run for $t=1,\dots,14$ (up to $L=360{,}360$).
2. **Capped prime-valuation product law.** For each prime $p\le t$ with
   $E_p=\lfloor\log_p t\rfloor$, the truncated valuation has probability
   $(p-1)/p^{e+1}$ for $e<E_p$ and $1/p^{E_p}$ for $e\ge E_p$. Independence
   over primes gives an exact `Fraction` density for $t=1,\dots,30$.
3. **Direct enumeration over $n=1,\dots,t!$** for $t=1,\dots,8$ (the period used
   in the paper), testing divisibility of $n$ by each divisor $1,\dots,t$.

Results reproduced in `experiments/results.json` (runtime ≈1.3 s):

- Methods 1 and 2 agree exactly for every $t\le14$; method 3 agrees with both
  for every $t\le8$.
- First exact values:
  $d_1=1$, $d_2=1/2$, $d_3=2/3$, $d_4=1/2$, $d_5=7/15$, $d_6=7/15$,
  $d_7=16/35$, $d_8=3/7$, $d_9=17/45$, $d_{10}=2/5$; full rational table for
  $t\le30$ is in `results.json`.
- The rigorous bounds $1/t!\le d_t\le1$ hold for all computed $t\le30$.
- Analytic constants: $\delta=1-(1+\log\log2)/\log2\approx0.0860713321$,
  $\lambda^*=1/\log2\approx1.4426950409$; both lie in their required intervals
  $(0,1)$ and $(1,2)$.
- **Positive controls:** `representable([1],1)` is true, `t=1` has exact
  density $1$, and `{1,2,4}` represents $7$.
- **Negative controls:** the empty divisor set and `{2,3}` cannot represent
  $1$; a mutated rule omitting divisor $1$ gives density $0$ for $t=1$, which
  is rejected as inconsistent with the exact value $1$.

These are finite sanity checks only; the general theorem is proved in Lean.
They agree with the periodicity/density method of the Kruer–Kohlmeyer paper
(which does not itself tabulate explicit $d_t$ values) and with the independent
finite tables posted on EPD (`PARTIAL` submissions `49ycpt` and `23hzeg`).

## Gate 3 — AND-OR proof blueprint and digest

Every terminal mathematical claim below is **(a) Lean-kernel verified** in
`lean/Erdos859Disproof.lean`; the prose is a digest of the formal development
and of the Kruer–Kohlmeyer paper.

### Statement target and reduction

- **Exact endpoint.** `Bounty.target : ¬ (type_of% @Erdos859.erdos_859)`.
- **Existence/uniqueness of density.** `divisorSumSet_hasDensity t` proves
  `DivisorSumSet t` has natural density `divisorDensity t` for every `t`.
  Periodicity modulo $t!$ gives existence; uniqueness of limits identifies any
  `d t` occurring in the conjectural existential with the canonical
  `divisorDensity` eventually.
- **Analytic contradiction (`counterexample_of_estimates`).** If
  `RequiredDensityEstimates` holds, then no positive-constant power law is
  equivalent to the density.

### Leaf A — analytic obstruction

- **`not_equivalent_of_liminf_and_scaled_limit`** (`(a)`, elementary-rigorous
  and kernel-verified):
  Suppose $d_t \sim c/(\log t)^p$ with $c>0$. Write
  $d_t=\varphi(t)c/(\log t)^p$, $\varphi(t)\to1$. Taking logarithms gives
  $-\log d_t/\log\log t = p -(\log c+\log\varphi(t))/\log\log t\to p$, so
  $\liminf(-\log d_t/\log\log t)=p$. Multiplying by $(\log t)^p$ gives
  $(\log t)^p d_t\to c>0$.
- Therefore $(\log t)^\delta d_t\to0$ together with
  $\liminf(-\log d_t/\log\log t)=\delta$ excludes every $c,p$: the first limit
  forces $p=\delta$, and the second then forces $c=0$, contradiction.
  Formalized in `not_equivalent_of_liminf_and_scaled_limit` via
  `tendsto_log_rate_of_equivalent` and `tendsto_scaled_of_equivalent`.

### Leaf B — upper estimate

- **`divisorDensity_critical_scaled_tendsto_zero`** (`(a)`, kernel-verified):
  $$\lim_{t\to\infty}(\log t)^\delta d_t=0.$$
  Paper proof route: a support estimate for integers with a divisor in a
  short interval below $t$, a stopping-prime reduction and restoration of
  prime powers, a squarefree/powerful decomposition with an ordered-simplex
  bound, and a dyadic sum transferring the Ford-type logarithmic saving to
  $d_t$. The Lean file contains the corresponding finite uncertainty,
  radical, powerful-part, squarefree and dyadic modules used to bound
  `divisorDensity` along the critical scale. This is the upper estimate in
  Theorem 1.1 of Kruer–Kohlmeyer.

### Leaf C — lower estimate

- **`divisorDensity_log_rate_liminf`** (`(a)`, kernel-verified):
  $$\liminf_{t\to\infty}\frac{-\log d_t}{\log\log t}=\delta.$$
  Paper proof route:
  1. **Tilted finite prime model.** For a tilt $\lambda\in(\lambda^*,2)$,
     selected-prime probabilities $\lambda/(p+\lambda-1)$ and block cost
     $J(\lambda)=\lambda\log2-1-\log(\lambda\log2)$ give an event of
     probability $\exp[-k(J(\lambda)+o(1))]$ containing a proper divisor cube
     and positive logarithmic-support measure.
  2. **Pairs, practical seed, mesh.** Successive prime pairs enlarge the
     logarithmic support, remove small Fourier phases through an adaptive
     high-prime window chosen from the past configuration, propagate a mesh
     down to a reserve divisor, and produce bounded-coefficient
     representations; a practical divisor makes the summands distinct.
  3. **Change of measure.** Average first in harmonic measure and apply
     Hölder's inequality once to return from the tilted law to the original
     prime law, retaining the critical exponent and extracting arbitrarily
     large individual targets satisfying
     $d_t\ge\exp[-(\delta+\varepsilon)\log\log t]$.
  4. **Liminf identification.** Combine with Leaf B: the upper estimate gives
     $-\log d_t/\log\log t\ge\delta$ eventually along the full sequence,
     while the lower construction gives values at most $\delta+\varepsilon$
     arbitrarily far out; hence the liminf equals $\delta$.

### Assembly

`counterexample_of_estimates` applies the analytic obstruction to
`divisorSumSet_hasDensity` and the two limits
`divisorDensity_log_rate_liminf` (Leaf C) and
`divisorDensity_critical_scaled_tendsto_zero` (Leaf B). The final endpoint
`Bounty.target` is that theorem transported to the exact type
`¬ (type_of% @Erdos859.erdos_859)`. No `WALL` remains.

## Gate 4 — mechanical verification and adaptation audit

- **Checked file.** `lean/Erdos859Disproof.lean`, 36,254 lines,
  1,724,117 bytes, SHA-256
  `f13c52c3231ba66a015a80d94801a4bf9e4beee77191e842a30d4b3162e8649e`.
- **Theorem.** `Bounty.target : ¬ (type_of% @Erdos859.erdos_859)`.
- **Provenance.** Adapted from
  `JENW1N/complete-math-solutions/proofs/Erdos859Counterexample.lean` (commit
  `8b9db1d8c0ded5398d5e4e4bbdf8f2ec14ce5c23`, SHA-256
  `bebc763e69acfecdbac6744e883eb44f26b560e11056c8d630201f01c4a112ee`).
  Changes relative to that file are non-mathematical:
  1. removed `import TaskSupport` (its `unsafe def` elaborators are not needed
     and fail our static hygiene policy);
  2. replaced `fcTypeOfName% "Erdos859.erdos_859"` by the built-in
     `type_of% @Erdos859.erdos_859` in the two theorem statements (and one
     docstring mention), eliminating any dependency on the helper module;
  3. removed the 976 trailing diagnostic `#print axioms` / `#check` command
     lines so the axiom audit is performed cleanly by `tools/check_lean.sh`;
  4. added an attribution/adaptation header comment.
  No proof step, definition, or arithmetic estimate was altered.
- **Kernel check.** `tools/check_lean.sh --file
  problems/erdos-859/lean/Erdos859Disproof.lean --theorem Bounty.target
  --json problems/erdos-859/verify/lean_report.json --timeout 880` accepted
  (`verdict: accepted`, `reason: ok`), with axioms exactly
  `[propext, Classical.choice, Quot.sound]` and zero error lines. Static lint
  found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`,
  custom `axiom`, `unsafe`, or debug options.
- **Upstream copy.** `lean/UPSTREAM_859.lean` SHA-256
  `b5740250e9f4c57ebeed08646a67ba8fabe3f8d3b85449143e909b6b91da8698`
  equals the pinned Formal Conjectures file at commit `9097e2f9`. The
  theorem's type literally negates that upstream constant; because the main
  theorem is a negation, `manifest.json` omits the positive
  `lean_upstream_decl` bridge flag and records the negated declaration
  separately. No positive-statement bridge can be valid for a complete
  refutation.
- **Mechanical limitation.** This verifies the formal statement against the
  pinned declaration; statement-fidelity to the informal prose is the subject
  of the blind reviews and literature audit above. The proof file is 1.7 MB of
  dense finite-estimate formalization; the prose digest is explanatory, not a
  substitute for the kernel check.
