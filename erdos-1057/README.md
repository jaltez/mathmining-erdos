# Erdős Problem #1057 — Complete Affirmative Proof (Independent Lean 4 Kernel Verification)

## Statement

Let $C(x)$ count the number of Carmichael numbers in $[1, x]$. Erdős Problem #1057 (Guy Problem A13) asks whether
$$C(x) = x^{1 - o(1)}, \qquad \text{i.e.,} \qquad \lim_{x \to \infty} \frac{\log C(x)}{\log x} = 1.$$

The pinned Formal Conjectures declarations (`FormalConjecturesForMathlib/NumberTheory/Carmichael.lean` and `FormalConjectures/ErdosProblems/1057.lean`, commit `9097e2f9`, archived verbatim in `lean/UPSTREAM_Carmichael.lean` and `lean/UPSTREAM_1057.lean`) are:
```lean
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

theorem erdos_1057 :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1)
```

## Answer

**Yes.** The standalone Lean 4 file `lean/Erdos1057Solved.lean` unconditionally proves the exact pinned statement:
```lean
theorem Erdos1057.erdos_1057_solution :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (carmichaelCounting x) / Real.log x)
      Filter.atTop (nhds 1)
```
with zero `sorry`, zero custom axioms, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Mathematical Content

Since $0 \le C(x) \le x$ gives $\frac{\log C(x)}{\log x} \le 1$ for $x > 1$, the limit follows once $C(x) \ge x^{1-\varepsilon}$ eventually for every $\varepsilon > 0$ (`counting_limit_of_lower_bound`, line 201362). The formal proof establishes this unconditionally through four main components:

1. **Analytic $23/24$ zero-free half-plane (`OAI.ApplicationAudit.nonprincipal_LFunction_ne_zero`, line 354478):** For every nonprincipal Dirichlet character $\chi$ and $\Re s > 23/24$, $L(s, \chi) \ne 0$ (for the actual Mathlib Dirichlet $L$-functions), supplied via `actual_zero_free` (line 354511). Via smoothed explicit-formula estimates, this yields a twisted von Mangoldt bound with power saving exponent $\beta = 95/96$ (`primitive_twistedPsi_power_saving`, line 354516) and large-modulus prime character cancellation on $(y/4, 5y]$ for $\log L \le y^\delta \log(5y)$ (`Bounty.WeakZeroFree.wideAmbientPrimeCancellation_of_zero_free`, line 355155).
2. **Unconditional wide smooth shifted-prime supply (`WideSmoothShiftedPrimeSupply`, line 249057):** For every $0 < \delta < 1/4$ and $\sigma > 0$, all sufficiently large $x$ admit a finite set of primes $P \subset (2x, 33x]$ with $|P| \ge x^{1-\sigma}$ and $P^+(p-1) \le x^\delta$. Rather than assuming this as an input, the proof derives it from a weighted candidate-integer construction on $(e^T, 16e^T]$ via sieve comparison, half-active block bounds, selected central moments, and uniform numbered signed residue bounds (`candidate_uniform_numbered_residue_bounds` line 392925 $\to$ `candidate_selected_residue_bounds` line 393122 $\to$ `target_of_selected_residue_bounds` line 369323).
3. **Subgroup pruning, Fejér polynomial, and Bernoulli subset-product transfer (`finite_carmichael_transfer`, line 175480; `finite_carmichael_counting_bound`, line 175586):** Rescaling the smooth shifted-prime supply to $(y/4, 5y]$ with modulus $L = \operatorname{lcm}_{p\in P}(p-1)$, subgroup pruning removes poorly supported character directions in $(\mathbb{Z}/L\mathbb{Z})^\times$, low-order characters have discrete separation from $1$, and high-order characters are controlled via the nonnegative Fejér polynomial and the ambient character cancellation bound. Selecting subsets via an independent Bernoulli distribution concentrates subset size near $y^\eta$ while giving a Fourier lower bound on the probability that $\prod_{p\in S} p \equiv 1 \pmod L$. By Korselt's criterion (`isCarmichael_of_korselt`, line 171528; `isCarmichael_prod_of_dvd`, line 171562), every such subset of size $\ge 2$ yields a distinct Carmichael number.
4. **Parameter selection and continuous coverage (`asymptotic_density_parameters_at`, line 201721):** Choosing $e = \min\{\varepsilon/16, (1-\beta)/16, 1/32\}$, $\delta = e/8$, $\eta = \nu = e$, $\sigma = e/16$ (with $\beta = 95/96$) transfers the discrete entropy lower bound to every sufficiently large real $x$, yielding `Bounty.target` (line 393134) and `Erdos1057.erdos_1057_solution` (line 393152).

This resolves Erdős #1057 (`C(x) = x^{1-o(1)}`). It does not claim Pomerance's finer conjectural asymptotic (`erdos_1057.variants.pomerance`).

## Attribution and Nature of This Contribution

All mathematics and Lean proof tactics are prior work, explicitly credited here:
- **Mathematical solvers:** **Jensen Kohlmeyer** (`JENW1N`), **Liam Kruer** (`lkruer`), **Will Howe** (`H0W4RD-dev`), and **Grant Huffman** (`Ghuffy1`), published in `JENW1N/erdos1057-lean` (commit `fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3`, October 2026; Justin Sun Prize PR `TheJustinSunPrize/awards#4874`, pending).
- **Lean formalization:** **Jensen Kohlmeyer** and **Liam Kruer**, using OpenAI Codex and OpenAI's Lean Dirichlet $L$-function development (`OAI.NumberTheory.DirichletL...`) on top of Lean 4 and Mathlib.
- **Related later proof:** **Andrew Granville with Claude**, *The number of Carmichael numbers up to $x$* (`arXiv:2612.25606v2`, December 2026), gives an independent second proof explicitly citing the Kohlmeyer–Kruer–Howe–Huffman Lean proof (`[KKHH]`).

**This bundle claims no original mathematical discovery or priority.** Its contribution is an independent standalone Lean 4 kernel and axiom audit against the clean pinned Formal Conjectures statement (`9097e2f9`) with `TaskSupport` removed, a definitional-equality (`rfl`) statement bridge verified in pinned Formal Conjectures (`v4.33.1`), an exact finite Carmichael sanity verification up to $10^6$, literature audit, proof digest, blind cross-family adversarial reviews, and public archival. On 2027-01-02, `erdosproblemaday.com/problem/1057` still displays `OPEN` (database updated `2025-09-28`) with 0 reader submissions and only a July 2026 `PARTIAL` working report, and Formal Conjectures `9097e2f9` still contains `sorry` on `erdos_1057`.

## Mechanical Verification

- **Mode:** Lean 4 (`verification_mode = "lean"`).
- **Standalone Lean file:** `lean/Erdos1057Solved.lean` (393,157 lines, 17,720,204 bytes; SHA-256 `1ff0d316ae484eb96a846b53eb38069fdbabb384cb806eaa5aa500cd7eb1060c`), importing only `Mathlib`.
- **Upstream source & adaptation transparency:** Derived from `JENW1N/erdos1057-lean/standalone/Challenge.lean` at commit `fd7bc2c` (17,716,380 bytes; SHA-256 `20df80a9cba8503fe6cfceeccc6de2e7b7db94beb0532eed064ca1e2a65ff667`). Non-mathematical edits only:
  1. Replaced `import FormalConjectures.ErdosProblems.«1057»` and `import TaskSupport` with `import Mathlib` plus the verbatim definitions of `IsCarmichael` and `Erdos1057.carmichaelCounting` from pinned Formal Conjectures `9097e2f9` (`lean/UPSTREAM_Carmichael.lean`, SHA-256 `ba4b97709516e66296b989b826d1d3f4e2989ba0ebce323f25d3baefd2c0ad51`; `lean/UPSTREAM_1057.lean`, SHA-256 `b745b583e5bca11bdfdc85ff32e7ba32c26f1762af0fc0c07cd90912b34bfc39`).
  2. Replaced all 17 occurrences of the `TaskSupport` elaborator `fcTypeOfName% "Erdos1057.erdos_1057"` with its expanded proposition `(True ↔ Filter.Tendsto (fun x : ℝ ↦ Real.log (Erdos1057.carmichaelCounting x) / Real.log x) Filter.atTop (nhds 1))`.
  3. Added the 3-line wrapper `Erdos1057.erdos_1057_solution := Bounty.target.mp True.intro` stripping the `True ↔` wrapper to match the clean `9097e2f9` statement.
  No proof step was changed.
- **Lean kernel & axiom audit (`verify/lean_report.json`):** Checked with `tools/check_lean.sh` under Lean `v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` (elapsed wall time 11m 20.7s, peak RSS 24.0 GB). Result: `verdict: accepted`, `reason: ok`, `theorem: Erdos1057.erdos_1057_solution`, `axioms: [propext, Classical.choice, Quot.sound]`, `error_lines: []`. Comment-stripped static lint confirmed zero code occurrences of `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, custom `axiom`, `unsafe`, or `set_option debug.`.
- **Pinned Formal Conjectures definitional bridge (`verify/statement_bridge.lean`):** Compiled against pinned `FormalConjectures.ErdosProblems.«1057»` (commit `9097e2f9`, Lean `v4.33.1`), confirming by `rfl` that the exact definition bodies and target proposition copied verbatim into `lean/Erdos1057Solved.lean` are definitionally equal to `_root_.IsCarmichael`, `Erdos1057.carmichaelCounting`, and `type_of% @Erdos1057.erdos_1057`.

## Exact Finite Computational Sanity Check

`experiments/sanity1057.py` (pure Python standard library, exact integer arithmetic; output in `experiments/sanity1057_output.json`):
- Exhaustively verified exact equivalence between the literal Formal Conjectures Fermat-pseudoprime definition of `IsCarmichael` and Korselt's criterion for every integer $0 \le n \le 50{,}000$ (0 mismatches).
- Enumerated all Carmichael numbers up to $10^6$ via Korselt's criterion and re-verified every candidate and its neighbors $c \pm 1$ directly against the literal Fermat definition.
- Positive controls passed (first 10 Carmichael numbers: `561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341`); negative controls passed (`0, 1, 2, 3, 4, 9, 15, 341, 560, 563, 1104, 1728, 561^2 = 314721`).
- Exact counts match OEIS A006931: $C(10^3) = 1$, $C(10^4) = 7$, $C(10^5) = 16$, $C(10^6) = 43$ ($\log C(x)/\log x = 0.272245$ at $x = 10^6$).

## AI Disclosure

- **Original proof & formalization:** Jensen Kohlmeyer, Liam Kruer, Will Howe, and Grant Huffman, using OpenAI Codex and OpenAI's Lean Dirichlet $L$-function development.
- **Adaptation, verification & archival (this bundle):** Gemini 4 Neon (Antigravity) performed the Gate 1 literature/fidelity audit, removed `TaskSupport`, added the exact `9097e2f9` endpoint wrapper and `rfl` statement bridge, executed the Lean 4 kernel/axiom audit and exact Python sanity checks, and drafted the research/submission documentation. Blind cross-family adversarial reviews were performed by independent cold reviewer seats (DeepSeek V4.1 Flash via `opencode-go`, as the `omp` CLI returned HTTP 429; and a cold Gemini Neon subagent), archived in `reviews/`.
