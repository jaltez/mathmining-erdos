## Cold Referee Audit — Erdős Problem #709 Submission

### 1. Statement fidelity
`SUBMISSION.md` works with the exact upstream definitions in `UPSTREAM_709.lean`:

- `HasDistinctMultiples` is defined via an injective choice map into `window start length = Icc (start+1) (start+length)`.
- `IsAdmissible n c` quantifies over all `A` with `A.card = n`, all `a ∈ A` satisfying `2 ≤ a`, and all `start,length` with `c * A.sup id ≤ length`.
- `f n = sInf {c | IsAdmissible n c}`.

The Lean theorems use these exact upstream objects (`Erdos709.IsAdmissible`, `Erdos709.HasDistinctMultiples`, `Erdos709.f`), not weakened variants. No degenerate `n=0` loophole is used. For `n ≥ 1`, negative `c` is ruled out in Lean by the empty-window argument, so the `sInf` is a genuine infimum.

**Result: no statement-fidelity or loophole defect found.**

### 2. Independent arithmetic verification
Using exact `fractions.Fraction` arithmetic and Python recomputation:

- Dual slopes from `(r0,r*) = (-3,-1), s=1` give
  \[
  R_1=\{-3,-1,0,1\}.
  \]
- Dual slopes from `(r0,r*) = (-5,-2), s=1/2` give
  \[
  R_2=\{-9,-5,-3,-2,-1,0,1,3\},\qquad \operatorname{span}(R_2)=3-(-9)+1=13.
  \]
  All denominators are `1`, so `commonDen R₂ = 1`.
- Recursion:
  \[
  \beta_1=\frac74,\quad \theta_1=1-\frac{1}{\beta_1}=\frac37,\quad
  \log_2 C_1=\frac32;
  \]
  \[
  \beta_2=\frac{12}{7},\quad \theta_2=1-\frac{1}{\beta_2}=\frac{5}{12},
  \]
  and
  \[
  \log_2 C_2=\frac{\frac32+4(\frac74+1)}{2\cdot\frac74}
  =\frac{\frac32+11}{\frac72}
  =\frac{25}{7}.
  \]
- Hence
  \[
  C_2^{1/\beta_2}=(2^{25/7})^{7/12}=2^{25/12},
  \qquad
  2^{25/12}=4.237852377\ldots
  \]
  matching the Lean statement `f(n) ≤ 13 * ceil(2^(25/12) * n^(5/12))`.
- Exact integer check `2^25 * 4^12 < 17^12` confirms `2^{25/12} < 17/4`, and `13·2^{25/12} < 56`.
- The fixed point of `2 - 1/(2β)` is `1 + √2/2`, and
  \[
  1-\frac{1}{1+\sqrt2/2}=\sqrt2-1=0.414213562\ldots < \frac37.
  \]
- The Katz–Tao advanced-iteration fixed point satisfies
  \[
  \beta=\frac{3\beta^2+2\beta-2}{\beta^2+3\beta-2}
  \iff \beta^3-4\beta+2=0.
  \]
  The root in `(1,2)` is
  \[
  \alpha=1.675130870566646\ldots,\qquad
  1-\frac1\alpha=0.403031716762684\ldots
  \]
  matching the submission’s `0.40303172`. Numerical iteration also confirms the map is contracting near `α` (derivative about `0.242`).

**All explicitly load-bearing constants and exponents recompute correctly.**

### 3. Lean formalization audit
I inspected `Erdos709Upper.lean` and searched it for `sorry`, `axiom`, `native_decide`, `admit`, `unsafe`, etc. None occur.

The theorem types match the prose claims:

- `erdos_709_f_le_of_SD` proves the explicit `IsAdmissible → csInf_le → f n ≤ ...` bridge.
- `erdos_709_five_twelfths` proves the exact all-`n` bound with slope span `13`.
- `erdos_709_sqrt2_minus_one` proves
  \[
  \forall \varepsilon>0,\quad \operatorname{Erdos709.f}
  =O_{\mathrm{atTop}}\bigl(n^{\sqrt2-1+\varepsilon}\bigr).
  \]
- `hasSD_step` matches the Katz–Tao energy/popularity calculation:
  \[
  \beta'=\frac{4\beta-1}{2\beta},\qquad
  C'=\left(C\,2^{|R_0|(\beta+1)}\right)^{1/(2\beta)}.
  \]

The combinatorial steps (fiber Cauchy–Schwarz, iterated popularity, pigeonhole over `ν`, Hall aggregation over disjoint blocks) are all correctly implemented. In particular:

- `fiber_cauchy_schwarz` gives `|G|² ≤ N|V|`.
- `iterated_popularity` yields `|V| ≤ 2^m |V'|` and fiber lower bounds `|V|/(2^m N²)`.
- The dual-slope identity has both coefficients nonzero on `r ∈ R₀`.
- Hall is applied to every subset `S ⊆ A`, and disjoint-block endpoints cover the full interval exactly.
- The `one_block_of_SD` embedding
  `d ↦ (firstMult start d - z_min d, Qd)` has injective second coordinate and projections inside `divNbr`.

`verify/lean_report.json` reports `verdict: "accepted"` for
`Erdos709Upper.erdos_709_sqrt2_minus_one`, with axiom list
`[propext, Classical.choice, Quot.sound]` and no `sorryAx`. The only warnings in the tail are unused-variable/deprecation/linter warnings, not soundness issues.

**No Lean loophole, hidden hypothesis, or theorem-type mismatch found.**

### 4. Corollary 4: Katz–Tao bridge and rational-slope issue
I checked the Corollary 4 claims against `/tmp/kt01.txt`.

For `Φ(a,b)=(a+b,a)`:

- `det Φ = -1`, so `Φ ∈ GL₂(ℚ)`.
- `π_{-1}(Φ(a,b)) = b`, so `π_{-1}` is injective on `Φ(G)` exactly when `Prod.snd` is injective on `G`.
- For `r ∈ ℚ \ {-1}`,
  \[
  \pi_r(\Phi(a,b))
  =a+b+ra
  =(1+r)\left(a+\frac{b}{1+r}\right)
  =(1+r)\pi_{1/(1+r)}(a,b).
  \]
- `π_∞(Φ(a,b))=a=π_0(a,b)`.

Thus Katz–Tao rational-slope `SD(R_KT, β)` over `Z = ℝ` restricts to finite rational sets `G` and yields exactly `HasSD(R, β, C)`, with `R = {1/(1+r)}` (and `0` for `∞`). The target-slope conversion is correct.

I also checked the rationalization claim for Katz–Tao Theorem 4.2. The excluded choices in the construction are finite distinctness/properness exceptions. Starting from rational slopes, rational points of the relevant fractional-linear transformation group are infinite and dense enough to avoid finitely many exclusions. In the rigorous corner construction, using rational `r₁,r₂,r₃,r₄`, one may take
\[
\nu(g_2,g_3)=s\pi_{r_1}(g_2)+\pi_{-1}(g_3),
\qquad
s=\frac{r_4-r_3}{r_4-r_1},
\]
and the dual slope is then a rational function of rational slopes. Hence all iterates `T_j` and the final finite slope set `R` can indeed be kept in
`ℚ ∪ {∞} \ {-1}`.

The additive loss `C(R₀)/M` in Theorem 4.2 is harmless: the iteration map has derivative `<1` at `α`, so after choosing a finite number of iteration steps one can choose the parameters `M` large enough to make the accumulated exponent loss arbitrarily small. This gives the claimed `O_ε(n^{1-1/α+\varepsilon})` bound.

**Corollary 4 is mathematically sound modulo the cited Katz–Tao Theorem 4.2.**

### 5. Computational checker audit (`verify/check.py`)
- The checker does not import the Lean proof or `experiments/`; its algebraic checks are independent Python/Fraction re-implementations.
- Positive and negative controls are sensible: valid dual slope, valid matching, corrupted dual slope, impossible Hall matching, and false SD exponent.
- Independent recomputation of `R₁,R₂`, `L=13`, `β₁,β₂`, `C₁,C₂`, and the `θ` values is correct.
- The bipartite matching routine is a genuine Kuhn augmenting-path implementation.

Minor weaknesses:

- `check_sd_on_instance` uses floating-point `C2_val` and a `1e-12` absolute tolerance, despite the docstring saying “exact”; these stress checks are not a proof of the universal `HasSD` quantifier.
- The “96 finite-set” `HasSD` checks are only structured finite samples, not exhaustive verification.
- In `report.json`, the recursion constants for `k ≥ 3` use the conservative cardinality bound `|R_{k+1}| ≤ 2|R_k|+2`, rather than exact realized cardinalities.
- The `exact_bound_k2` line is arithmetically correct (`13·2^{25/12}<56`) but is an extra numerical comment, not a Lean theorem.

These are verification-strength limitations, not errors in the main Lean proof.

### 6. Literature / citation audit
The Katz–Tao theorem, Lemma 3.4, Corollary 3.5, and Theorem 4.2 statements are confirmed by `/tmp/kt01.txt`, including the exponents
\[
\frac{4\beta-1}{2\beta},
\qquad
\frac{3\beta^2+2\beta-2}{\beta^2+3\beta-2},
\]
and the equation `α³ - 4α + 2 = 0`.

The other entries in `LITERATURE.md` (Green–Ruzsa, Tao 2025, van Doorn 2026, Kominers 2026, Star Fleet/erdosproblemaday prior `3/7` bound, registry audit) cannot be independently confirmed from the files permitted for this audit. They are not load-bearing for the Lean proof of Theorems 1–3, but the prior-art/novelty wording remains externally unverified.

---

## Objections

**OBJ-1 — MINOR.** `SUBMISSION.md`’s summary of Theorem 1 omits the nonemptiness hypothesis on `R`; the actual Lean theorem `erdos_709_f_le_of_SD` correctly includes `hR : R.Nonempty`, and `HasSD` for empty `R` would be vacuous/false for nontrivial `G`, so this is only a prose imprecision.

**OBJ-2 — MINOR.** Corollary 4 is not kernel-verified and its write-up compresses two details: (i) avoiding finitely many exceptional fractional-linear transformations while staying in `PGL₂(ℚ)`, and (ii) controlling accumulated additive losses across repeated Katz–Tao iterations. Both are valid after the explicit checks above, but the submission should spell them out for a self-contained proof.

**OBJ-3 — MINOR.** `verify/check.py` calls its finite `HasSD` tests “exact” while using floating-point exponentiation and `1e-12` tolerance; additionally, the `k ≥ 3` constant sequence in `report.json` uses an upper bound on slope-set cardinality, not exact realized cardinalities. This weakens the independent checker’s stated precision but does not affect the Lean proof.

**OBJ-4 — MINOR.** Most prior-art and bibliographic claims outside Katz–Tao cannot be independently confirmed from the permitted file set; `LITERATURE.md` records them as opened/verified, but they remain externally unverified here. They do not affect the mathematical validity of Theorems 1–3.

**OBJ-5 — MINOR.** The header comment in `Erdos709Upper.lean` refers to `erdos_709_of_SD`, while the formal theorem is named `erdos_709_f_le_of_SD`; the verified theorem list in `SUBMISSION.md` uses the correct name. Documentation-only mismatch.

No `FATAL` or `MAJOR` objection remains after independent recomputation, Lean inspection, and the Katz–Tao rational-slope check.

```text
OPEN_OBJECTIONS: 0
VERDICT: PASS
```
