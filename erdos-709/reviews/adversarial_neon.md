# Blind Adversarial Referee Report (Gemini Neon) — Erdős Problem #709 (`PARTIAL`)

## Scope of Audit
Audited exclusively against the 9 supplied artifacts: `adversarial_blind.md`, `UPSTREAM_709.lean`, `SUBMISSION.md`, `LITERATURE.md`, `Erdos709Upper.lean`, `verify/lean_report.json`, `verify/check.py`, `verify/report.json`, and `/tmp/kt01.txt` (Katz–Tao `arXiv:math/0102135v1`).

---

## 1. Statement Fidelity & Loophole Audit (`UPSTREAM_709.lean` vs `Erdos709Upper.lean` & `SUBMISSION.md`)
- **Upstream alignment**: `Erdos709Upper.lean` imports `FormalConjectures.ErdosProblems.«709»` directly and states all main theorems against the exact upstream definitions `Erdos709.f`, `Erdos709.IsAdmissible`, `Erdos709.HasDistinctMultiples`, and `Erdos709.window`. It never references any `sorry`-backed declaration in `UPSTREAM_709.lean` (`erdos_709.answer`, `erdos_709`, `ersu_lower`, `ersu_upper`, `van_doorn_lower`).
- **Non-degeneracy / loophole checks**:
  - `isAdmissible_nonneg` and `bddBelow_isAdmissible` prove `0 ≤ c` for every admissible `c` when `n ≥ 1` (using `A = {2, ..., n+1}` and `length = 0`), ruling out any `sInf ∅ = 0` or unbounded-below loophole in `Erdos709.f n = sInf {c | IsAdmissible n c}`.
  - `erdos_709_f_nonneg` verifies `0 ≤ Erdos709.f n` for all `n`, preventing any sign loophole in `Asymptotics.IsBigO`.
  - In `one_block_of_SD`, the shifted coordinates `firstMult start d - zmin * d` are formed in `ℚ` (not `ℕ`), avoiding `ℕ`-truncation when `zmin < 0` (e.g. `zmin = -9` for `R₂`), and `j = (scaledInt R r - zmin).toNat` is guaranteed non-negative by `Finset.inf'_le`.
  - `HasSD ∅ β C` is vacuously false (taking `G = {(0, 1)}` gives `1 ≤ C * 0^β = 0` for `β > 1`), so `HasSD R β C` mathematically implies `R.Nonempty`, matching the explicit `hR : R.Nonempty` hypothesis in `erdos_709_f_le_of_SD` and `erdos_709_isBigO_of_SD`.
- **Signature match**: `erdos_709_f_le_of_SD`, `erdos_709_isBigO_of_SD`, `hasSD_step`, `erdos_709_five_twelfths`, `erdos_709_isBigO_five_twelfths`, and `erdos_709_sqrt2_minus_one` all match the mathematical statements claimed in `SUBMISSION.md`.

---

## 2. Logical & Quantitative Verification (Independent Exact Recomputation)
All load-bearing identities, constants, and recurrences were independently verified in Python using exact `fractions.Fraction` arithmetic and symbolic checks:
- **Dual slope identity**: With `r' = r0 + (r - r0)/(s*(r - r*))`, `x = s*(r* - r0)/(r - r0)`, `y = s*(r - r*)/(r - r0)` (`r ≠ r0, r*`, `r0 ≠ r*`, `s ≠ 0`), on the hyperplane `a' = a + r0*b - r0*b'`:
  - `a`-coeff: `x + y = s`
  - `b`-coeff: `x*r + y*r0 = s*r*`
  - `b'`-coeff: `y*(r' - r0) = 1`
  Hence `x * π_r(g) + y * π_{r'}(g') = s * π_{r*}(g) + g'.2` holds identically, with `x ≠ 0, y ≠ 0`. Importantly, `hasSD_step` does **not** require dual slopes `r'` to be disjoint from `R₀ ∪ {r0, r*}` (indeed in Steps 1–2, `dualSlope` intentionally maps `0 ↦ 0` and `1 ↦ -1`), and every step of the Lean proof (`himg_eq`, `hdisj`, `iterated_popularity`, `fiber_pigeonhole`) remains valid without that disjointness hypothesis.
- **Step 1 (`hasSD_step1`)**: `R₀ = {0, 1}`, `(r0, r*, s) = (-3, -1, 1)` gives duals `{0: 0, 1: -1}`, `R₁ = {-3, -1, 0, 1}` (`|R₁| = 4`), `β₁ = (4·2 - 1)/(2·2) = 7/4`, `log₂ C₁ = (0 + 2·3)/4 = 3/2`, `1 - 1/β₁ = 3/7`. Verified.
- **Step 2 (`hasSD_step2`)**: `R₁ = {-3, -1, 0, 1}`, `(r0, r*, s) = (-5, -2, 1/2)` gives duals `{-3: -9, -1: 3, 0: 0, 1: -1}`, `R₂ = {-9, -5, -3, -2, -1, 0, 1, 3}` (`|R₂| = 8`, all integers, `Q = 1`, `L(R₂) = 3 - (-9) + 1 = 13`). `β₂ = (4·7/4 - 1)/(2·7/4) = 12/7`, `log₂ C₂ = (3/2 + 4·11/4)/(7/2) = 25/7`, `1 - 1/β₂ = 5/12 < 3/7`, `C₂^(1/β₂) = 2^(25/12) ≈ 4.237852`, `13·2^(25/12) ≈ 55.092081 < 56`. Verified.
- **Unbounded iteration (`betaSeq`)**: Fixed point of `β ↦ (4β - 1)/(2β)` in `(1, 2)` is `1 + √2/2 ≈ 1.70710678`, with `1 - 1/(1 + √2/2) = √2 - 1 ≈ 0.41421356 < 5/12 < 3/7`. Contraction factor `(2 - √2)/(2β_k) ≤ 1/2` holds for all `β_k > 1 + √2/2`, and `(1 - 1/β_k) - (√2 - 1) = (β_k - (1 + √2/2)) / (β_k(1 + √2/2)) ≤ β_k - (1 + √2/2) ≤ 2^{-k}`. Verified.
- **Katz–Tao Section 4 fixed point**: Fixed point of `g(β) = (3β² + 2β - 2)/(β² + 3β - 2)` satisfies `β³ - 4β + 2 = 0`, which has a unique root `α ≈ 1.675130870567` in `(1, 2)` (since `g'(β) = (7β² - 8β + 2)/(β² + 3β - 2)² > 0` on `[1, 2]`, iterates from `β₀ = 2` decrease monotonically to `α`). Exponent `1 - 1/α ≈ 0.403031716763 < 0.40303172`. Verified.
- **Bijection `Φ(a, b) = (a + b, a)`**: Invertible over `ℚ` (`det = -1`, inverse `(x, y) ↦ (y, x - y)`).
  - `π_{-1}(Φ(a, b)) = (a + b) - a = b = π_∞(a, b)`, so `snd|_G` is injective iff `π_{-1}|_{Φ(G)}` is injective.
  - For `r ∈ ℚ \ {-1}`, `π_r(Φ(a, b)) = (1 + r) a + b = (1 + r) π_{1/(1+r)}(a, b)` with `1 + r ≠ 0`, so `|π_r(Φ(G))| = |π_{1/(1+r)}(G)|`.
  - For `r = ∞`, `π_∞(Φ(a, b)) = a = π_0(a, b)`. Verified.

---

## 3. Audit of Corollary 4 Against Katz–Tao (`arXiv:math/0102135v1`, `/tmp/kt01.txt`)
Every requirement to transfer Katz–Tao Theorem 4.2 into `HasSD R β C` and `erdos_709_isBigO_of_SD` was checked directly against `/tmp/kt01.txt`:
1. **Constant uniformity (`≲` vs `HasSD`)**: In Katz–Tao Section 4, for fixed `R₀, β, M` (and hence fixed `R`), the implicit constant in `≲` depends only on `β, M, R, R₀` — independent of `G` and `N`. Katz–Tao's reduction `N ≫ 1` is harmless for `HasSD`: for `G = ∅`, `0 ≤ C · 0^{β'}` holds trivially; for nonempty `G` with `1 ≤ N ≤ N₀(β, M, R, R₀)`, since `{0, 1, 2} ⊆ R` (from `T₀`), `#(G) ≤ N² ≤ N₀² · N^{β'}`, so absorbing `N₀²` into `C` gives `HasSD R β' C` for **all** finite `G ⊆ ℚ²` (as a subset of `ℝ²`). Also `1 < α < β'`, satisfying `1 < β` in `HasSD`.
2. **Rationality preservation in Theorem 4.2**:
   - Base data `R₀ = {0, 1}` (`β = 2`) and `T₀ = {(0, 1, 2)}` are rational proper slopes.
   - For distinct proper rational `r₁, r₂, r₃` and rational `r₄ ∉ {r₁, r₃}`, solving `(a₁ + r₃ b₁) - λ(a₁ + r₄ b₁) = c(a₁ + r₁ b₁)` yields `λ = (r₃ - r₁)/(r₄ - r₁) ∈ ℚ` and `s = c = (r₄ - r₃)/(r₄ - r₁) ∈ ℚ×`, so `ν_{r₄}(g₂, g₃) = s π_{r₁}(g₂) + π_{-1}(g₃)` has rational `s ≠ 0` (and projectively so if any slope is `∞`).
   - Solving `s π_{r₁}(g) + π_{-1}(g') = x π_r(g) + y π_{r'}(g') + z(π_{r₂}(g) - π_{r₂}(g'))` gives `z = s(r - r₁)/(r - r₂) ∈ ℚ` and `r' = (z r₂ - 1)/(1 + z) ∈ ℚ ∪ {∞}`, an explicit rational function of `(r₁, r₂, r₃, r₄, r)`.
   - Fractional linear transformations `L ∈ PGL₂(ℚ)` fixing `-1` correspond in `t = 1/(r + 1)` coordinates to affine maps `t ↦ α t + γ` (`α ∈ ℚ×, γ ∈ ℚ`), induced by matrices `M ∈ GL₂(ℚ)` with `p + q = u + v`, `p ≠ u`, which indeed preserve `SD(·, β)`. Restricting e.g. to `α = 1` (`t ↦ t + γ`), avoiding any finite set of forbidden slopes for `L(R₀)` and their duals excludes only finitely many `γ ∈ ℚ`, guaranteeing rational `L(R₀) ⊂ (ℚ ∪ {∞}) \ {-1}`. (See `OBJ-2` for a minor wording imprecision in `SUBMISSION.md`.)
3. **Arithmetic Kakeya Conjecture over `ℚ`**: If `inf β = 1` over finite rational slope sets, then for any `ε > 0`, choosing `1 < β < min(2, 1 + ε)` gives `1 - 1/β < β - 1 < ε`, and `erdos_709_isBigO_of_SD` yields `f(n) = O_ε(n^ε)`. Valid.

---

## 4. Mechanical Verification Audit (`verify/lean_report.json` & `verify/check.py`)
- **Lean 4 kernel check (`verify/lean_report.json`)**:
  - `verdict: "accepted"`, `error_lines: []`, zero `sorry` warnings anywhere in the compiled file (warning line numbers 254, 370, 467 match `Erdos709Upper.lean` line-for-line).
  - Independent static scan of `Erdos709Upper.lean` confirms **zero** occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.
  - `#print axioms` on `Erdos709Upper.erdos_709_sqrt2_minus_one` reports strictly `[propext, Classical.choice, Quot.sound]`, which transitively certifies `erdos_709_isBigO_of_SD`, `erdos_709_f_le_of_SD`, `erdos_709_admissible_of_SD`, `hasSD_step`, `hasSD_base`, and `exists_hasSD_betaSeq`.
  - However, `verify/lean_report.json` did **not** explicitly run `#print axioms` on `erdos_709_five_twelfths` or `erdos_709_isBigO_five_twelfths` (flagged as `OBJ-1` below).
- **Python checker (`verify/check.py` & `verify/report.json`)**:
  - Non-circular exact `Fraction` verification of `dual_slope_identity` on a basis of `ℚ³`, exact construction of `R₁, R₂`, exact `L = 13`, exact integer proof of `2^(25/12) < 17/4`, and valid positive/negative controls (2 positive accepted, 3 negative rejected).
  - Minor weaknesses in auxiliary spot-checks (`matching_checks` only tests `length = 13*M` with `n ≤ 5 < 13`, floating-point tolerance in `check_sd_on_instance`, and `r_card` upper bound for `k ≥ 3`) are flagged as `OBJ-3` below. Because the Lean 4 kernel is the primary mechanical oracle for Theorems 1–3, these do not compromise soundness.

---

## 5. Citations, Novelty & Epistemic Tags
- All primary references are legitimate; Katz–Tao (2002, `arXiv:math/0102135v1`) was verified verbatim against `/tmp/kt01.txt`, and Erdős–Surányi (1959) and van Doorn (2026) match `UPSTREAM_709.lean`.
- Epistemic tags accurately separate `[a: elementary-rigorous, Lean 4 kernel-verified]` (Theorems 1–3) from `[b: rigorous modulo Katz–Tao 2002, Theorem 4.2]` (Corollary 4).
- Result is honestly typed `PARTIAL` and genuinely improves the previously known `3/7 ≈ 0.428571` upper-bound exponent down to `5/12 ≈ 0.416667` (explicit all-`n`), `√2 - 1 ≈ 0.414214` (Lean-verified), and `1 - 1/α ≈ 0.403032` (modulo Katz–Tao Theorem 4.2).

---

## Objections

- **OBJ-1 (`MINOR`) — `verify/lean_report.json` only runs `#print axioms` on `erdos_709_sqrt2_minus_one`**:
  `SUBMISSION.md` lists six verified theorems (`erdos_709_f_le_of_SD`, `erdos_709_isBigO_of_SD`, `hasSD_step`, `erdos_709_five_twelfths`, `erdos_709_isBigO_five_twelfths`, `erdos_709_sqrt2_minus_one`) and cites `verify/lean_report.json` for axiom cleanliness. While the first three are transitive dependencies of `erdos_709_sqrt2_minus_one` (and hence mechanically axiom-checked), `erdos_709_five_twelfths` and `erdos_709_isBigO_five_twelfths` are not called by `erdos_709_sqrt2_minus_one`. Full-file compilation without `sorry` warnings plus static inspection of `Erdos709Upper.lean` (zero `sorry`/`axiom`/`native_decide`/`decide`) confirms they are axiom-clean, so this is only an audit-log completeness gap; recording `#print axioms` for `erdos_709_five_twelfths` and `erdos_709_isBigO_five_twelfths` would tighten the artifact.

- **OBJ-2 (`MINOR`) — Minor imprecision in Corollary 4 prose**:
  In Section 4 of `SUBMISSION.md`, the parenthetical *"since only finitely many exceptional transformations are excluded"* (echoing Katz–Tao's informal remark) is imprecise for the 2-dimensional stabilizer of `-1` in `PGL₂(ℚ)` (`t ↦ α t + γ` in `t = 1/(r + 1)` coordinates): avoiding finitely many exceptional slopes excludes a finite union of 1-dimensional hyperplanes, not finitely many transformations; restricting to a 1-parameter subgroup such as `t ↦ t + γ` (`γ ∈ ℚ`) excludes only finitely many `γ ∈ ℚ` and yields the claimed rational `L`. Additionally, `= O_ε(n^{0.40303172 + ε})` slightly abuses `=` (it is an inclusion since `1 - 1/α ≈ 0.4030317168 < 0.40303172`), and writing out the explicit rational parameter `s = (r₄ - r₃)/(r₄ - r₁)` for `ν_{r₄}` would make the rationality audit self-contained.

- **OBJ-3 (`MINOR`) — Minor weaknesses and comment mismatches in auxiliary script `verify/check.py`**:
  (i) Step 4's comments claim to test `n = 2..6`, tight instances for `n = 2, 3, 4`, and lengths `3*M` and `13*M`, whereas the code only checks `n = 2..5` at length `13*M` (where `13 > n`, so a greedy matching always exists trivially). (ii) `check_sd_on_instance` uses floating-point `max_proj ** float(beta) + 1e-12` rather than exact integer powers. (iii) For `k ≥ 3`, `log2_C` in `report.json` uses the upper bound `r_card = 2*r_card + 2` from `R₂`, which does not correspond to `exists_hasSD_betaSeq`'s exact slope set (though `SUBMISSION.md` never cites `log2_C` for `k ≥ 3`). Since Lean 4 is the primary mechanical oracle for Theorems 1–3, none of these undermine the claimed theorems.

- **OBJ-4 (`MINOR`) — Minor docstring, quantifier, and bibliography polish**:
  (i) `Erdos709Upper.lean` line 10 docstring names the bridge theorem `erdos_709_of_SD`, whereas the actual declarations are `erdos_709_admissible_of_SD`, `erdos_709_f_le_of_SD`, and `erdos_709_isBigO_of_SD`. (ii) `SUBMISSION.md` lists Green–Ruzsa (2019) and Tao (2025) in References without citing them inline in the body. (iii) `SUBMISSION.md` Theorem 1 summary (line 11) omits `n ≥ 1` on the explicit all-`n` bound (it is stated explicitly on lines 13, 55, 81 and in `erdos_709_f_le_of_SD`, and mathematically `f(0) = 0 ≤ 0` also holds).

---

No `FATAL` or `MAJOR` flaws survived attack. All Lean-verified claims (Theorems 1–3) and the conditional reduction to Katz–Tao Theorem 4.2 (Corollary 4) are mathematically sound.

OPEN_OBJECTIONS: 0
VERDICT: PASS
