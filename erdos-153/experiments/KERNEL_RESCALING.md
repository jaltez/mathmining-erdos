# Gate 2 — Rescaling analysis of the step-kernel bound (option "M general, ≥128 bins")

Date: 2027-01-01. Scripts: `kernel_opt.py` (uniform grid), `kernel_opt_nonuni.py` +
`quick_rel.py` (relative-width endpoint grids), `quick_eval.py`. Raw numbers:
`kernel_scaling_results.json`, `quick_eval.json`.

## 1. What the certified constant is

With `M` bins per half, antitone heights `H_p ≥ 4.5`, envelope `j_p = ⌊H_p + ½⌋`,
`K_p = 2 j_p H_p − j_p²`, nested bands `k_1 > k_2 > k_3`, `G_ij = K_{p(i,j)} − B_ij`,
`A = (8 Σ H_p − 2 Σ_l l k_l)/M`, the Lean chain of Sections 3–5 gives

    Q (n+1)/n  ≥  κ A − Σ_ij G_ij c_i c_j − o(1),     Σ c_i = 1,  M Σ c_i² ≤ κ.

The AM–GM Schur test `schur_amgm_32` runs on the **shifted** matrix `G + σJ` (σ = 25.04 in
the published file). Because `Σ c = 1` is known, this is strictly tighter than `λ_max(G)·Σc²`:
the unshifted test on the published tables gives only 21.31, the shifted one 25.09
(Lean certifies 25.04 after integer rounding). The Schur-tight value of the whole chain is

    C(H, k, σ) = σ + A − λ_max(G + σJ)/M            (κ → 1, the binding case),

and `C` is jointly concave in `(H, σ)` (K_p is convex piecewise-linear in H_p), so the
optimiser converges to the global optimum; `direct_min` (independent projected-gradient
min over the simplex) agrees to 10⁻².

## 2. Uniform grid: the convergence law

| M | optimal C | bands (k₁,k₂,k₃) | Δ on doubling |
|---|---|---|---|
| 32 | 25.10 | 27, 14, 5 | — |
| 64 | 26.45 | 54, 28, 10 | +1.35 |
| 128 | **27.48** | 108, 56, 20 | +1.03 |
| 256 | 28.23 | 216, 112, 40 | +0.76 |
| 512 | 28.78 | 432, 224, 80 | +0.54 |

The increments shrink by ×0.74 per doubling: `C∞ − C(M) ≍ M^{−0.43}`, extrapolated
`C∞ ≈ 30.3` (Prieto's continuous kernel: 30.14). **Hence 128 uniform bins give 27.5, not
~30**; reaching 29.5 would need M ≈ 2000. The loss is the step approximation of the
optimal kernel near the endpoints, where `H*(s) ≈ 2/(f*f)(s) ∼ s^{−1/2}`.

## 3. Relative-width endpoint grids

Refining the first/last bin geometrically (relative width ε, K levels at each end) keeps
the proof structure but needs the *weighted* Schur test `Σ G_ij c_i c_j ≤ R Σ c_i²/δ_i`
(weights `W_j δ_j` in `schur_amgm`, which is the existing lemma with a different
conclusion) and general `K̃`, `B` tables instead of `fold(i+j)`, `band(|i−j|)`.

| grid | bins | C |
|---|---|---|
| uniform 32 | 32 | 25.10 |
| rel M=32, ε=¼, K=10 | 52 | 27.16 |
| rel M=64, ε=¼, K=6 | 76 | 27.49 |
| rel M=64, ε=⅛, K=20 | 104 | 28.07 |
| uniform 256 | 256 | 28.23 |

Refinement removes the first-bin loss (≈ +1.5 at M = 64) and saves a factor ≈ 2–2.5 in
bin count at equal constant; it does not change the law (deeper values in `quick_rel.py`
are under-converged lower bounds).

## 4. Lean kernel cost of the M×M certificate

`match` tables: 128×128 `decide` = 150 s. Nested-`if` tables (binary search): 128×128 =
26 s, 256×256 = 159 s, 512×512 ≈ 20 min. Practical ceiling ≈ 256–300 bins
(`check_lean.sh --timeout` must be raised accordingly).

## 5. Consequences for the plan

* "M general + ≥128 bins → ~30" is not attainable: the realistic certified targets are
  **27.48** (uniform 128), **28.23** (uniform 256), **≈ 28.1** (rel grid, 104 bins) or
  **≈ 29.5** (rel grid M=256, ε=⅛, K=20, ≈ 294 bins — extrapolated, not yet computed).
* Since the `decide` cost caps M at ≈ 256, a *variable*-M rewrite buys little; a literal
  M (or a general *grid* with certificate tables) is the useful abstraction.

## 6. Outcome (implemented 2027-01-01)

Option 3 as originally posed ("M general, ≥128 bins → ~30") was not attainable; the implemented
option is the **uniform 256-bin kernel** (the practical `decide` ceiling):

* `schur_cert_256.json`: `M = 256`, height scale `100`, bands `(220, 116, 36)`, `ΣH_num = 168098`,
  `R_256_100 = 1232784`, shift `2822`, integer certificate `C = 28.22`, min Schur slack `141204`.
* `gen_lean_256.py` regenerates `lean/Erdos153.lean` mechanically from the published M=32 source
  (`Erdos153_M32_source.lean`); the checker `verify/check.py` parses the balanced `if` tables.
* Lean headline: `∀ n ≥ 10^36, Q(A) ≥ 28.19` and `∀ᶠ n, 28.19 ≤ f n` (`2819/100`), with the
  asymptotic constant `28.22`; axiomas `[propext, Classical.choice, Quot.sound]`.
* Relative-width endpoint grids remain a possible future step (≈ +1.5 at ~2.5× fewer bins in the
  prototype, section 3), requiring the weighted Schur test and general `K̃`, `B` tables.
