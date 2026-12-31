# Blind Adversarial Referee Report — Erdős Problem #25 (Claimed PARTIAL)

## 1. Statement Fidelity & Loophole Check

- Upstream `erdos_25` predicate: `∀ i, (x:ℤ) < seq_n i ∨ ¬((x:ℤ) ≡ seq_a i [ZMOD seq_n i])`. The local `delayedSiftedSet Q a := {x | ∀ q ∈ Q, (x:ℤ) < q ∨ ¬(...)} ` matches the predicate **form** verbatim (quantification over a `Finset` vs. over `i` in a `StrictMono` sequence; since moduli are strictly increasing hence distinct, the set `Q` captures the same predicate — see OBJ-1).
- Edge cases audited:
  - **`Q = ∅`**: `Finset.lcm id ∅ = 1`, `periodicDensity ∅ a = 0`, `delayedSiftedSet ∅ a = univ`; `lcmAll_pos` vacuous hypothesis fine; Theorem 4 requires `Q.Nonempty`. No division-by-zero or `sSup ∅` traps. ✔
  - **`Q₀ = 1`**: dyadic condition `1 ≤ 2q ∧ q ≤ 1` forces `q = 1`; `μ({1}, a) = 1 ≥ 1/16 = δ²/(16(log 1+1))`. Consistent. ✔
  - **`|Q| = 1`**: Theorem 2 with `Q' = {q}` reads `1/q² ≤ μ · 1/q`, i.e. `μ ≥ 1/q`, exact since a single class covers `1/q` of a period. ✔
  - **Negative residues `a(q) < 0`**: `Int.ModEq` handles them; `card_modEq_range` uses `r % M` normalization correctly; checker tests `incoherent_negative` and the positive control `{4:−4, 6:−5, 8:2}`. ✔
- **No degenerate escape**: the PARTIAL claim is explicitly for fixed finite `(Q,a)`; no attempt is made to launder a finite statement into the infinite conjecture.

## 2. Mathematical Correctness (independently recomputed)

- **Theorem 1** (`moment_domination`): expansion `f^k = Σ_f 𝟙(∀i, x ≡ a(fᵢ))`, termwise bound `|S_f| ≤ L/lcm(f)` (nonempty case: contained in one residue class mod `M`; empty case trivial) vs. exact `L/M` for `a≡0`. Sound; spot-checked at `k=2`, `Q={4,6}`, `a={4:0,6:1}`: `5/12 ≤ 7/12` ✓.
- **Theorem 2**: `E[f]² ≤ μ'·E[f²]` on the support via discrete Cauchy–Schwarz, then `E[f_a²] ≤ E[f_0²] = Σ 1/lcm`, then monotonicity `μ(Q') ≤ μ(Q)` via `unionCard_mul` (bijection `(r,j) ↦ jL+r` verified line-by-line). Sound.
- **Theorem 3**: `1/lcm = gcd/qr ≤ (4/Q₀²)gcd` (since `qr ≥ Q₀²/4`); `Σφ(d)c(d)² ≤ Q₀Σc(d)` from `φ(d) ≤ d`, `c(d) ≤ Q₀/d`. Correct. Numeric check `Q₀=4, Q'={2,3,4}`: `Σ1/lcm = 25/12 ≤ 27/50 = 4·3·(50/9)/4` ✓; `thm3_bound = 27/800` matches `report.json` ✓.
- **Theorem 4**: Markov truncation `|Qbad|T ≤ Q₀H` with `T = 2Q₀H/|Q|` gives `|Q'| ≥ |Q|/2`; `μ ≥ δ²/(16H)`. Recomputed exactly for all 6 sample rows: e.g. `Q₀=4, δ=3/4, H₄=25/12 → 27/1600` ✓; `Q₀=6 → 5/441` ✓; `Q₀=8 evens → 315/97408` ✓; `Q₀=10 composites → 126/36905` ✓. `H_{Q₀} ≤ log Q₀ + 1` (Lean induction via `1/(k+2) ≤ log((k+2)/(k+1))`) correct; also spot-checked numerically. Constants `4`, `16`, `log Q₀ + 1` all verified.
- **Theorem 5**: trivially correct pointwise implication (`q ≤ x` kills the `< q` disjunct).
- **Corollary 5A** (prose, disclosed as such): eventual periodicity ⇒ natural and log density exist and equal `1 − μ`. Correct; finitely many modifications don't affect either density.
- Quantitative narrative: `δ ≫ (log Q₀)^{−C} ⇒ μ ≫ (log Q₀)^{−(2C+1)}` follows correctly from Theorem 4; the converse limitation (summability of `(log Q₀)^{−1}` along `2^{2^j}` scales) is honestly stated. No non-sequitur.
- Lean-verified theorems are cleanly separated from prose corollaries (5A) and the explicitly `(b: modulo Turán)` conditional remark. ✔

## 3. Mechanical Verification Audit

- `lean_report.json`: verdict accepted, axioms exactly `[propext, Classical.choice, Quot.sound]`, no `sorry`/`native_decide`; `erdos_25_all_headline` bundles all five headline statements and its statement in `Erdos25.lean` matches the prose claims of Theorems 1–5 exactly (I compared each conjunct against the prose). No hidden extra hypotheses (e.g., coherence) in the Lean statements.
- `check.py`: exact `Fraction` arithmetic throughout; two genuinely independent methods (direct period-`L` enumeration vs. iterated CRT tuple-density summation) compared by **exact equality**; Euler-totient gcd identity cross-checked; negative controls are real traps (reversed domination fails on the incoherent `{4:0, 6:1}` since `4k ≡ 1 mod 6` is unsolvable — I verified `7/12 > 5/12` independently; delayed-cutoff trap at `x=2 < 4` correctly rejected). No circularity: checker shares no code with the search and recomputes `experiments/results.json` rows from `Q₀` alone.
- Spot-recomputation of `report.json` sample values (`thm2_bound_Q = 169/300` for `Q₀=4` via `Σ1/q = 13/12`, `Σ1/lcm = 25/12`) confirms internal consistency.
- Residual trust items: MINOR (OBJ-5, OBJ-6 below).

## 4. Scope & Citations

- `PARTIAL` is honest; wall diagnosis is coherent. Davenport–Erdős (1951) and Turán (1934) are genuine. 2026-era citations (Chojecki, Wang, `royim7`) cannot be verified in this session — flagged, but they are context, not load-bearing (none of the Lean-verified theorems depends on them).

## Objections

- **OBJ-1 (MINOR)**: `delayedSiftedSet` quantifies over a `Finset Q`, while `erdos_25` quantifies over sequence indices; the identification (strictly increasing ⇒ distinct moduli ⇒ same set) is never formalized. Immediacy makes this harmless.
- **OBJ-2 (MINOR)**: the Turán-based sharpness exponent `log 2 ≈ 0.69315` rests on an unproven "standard squarefull-part truncation" sketch; explicitly flagged as conditional `(b)` and not load-bearing.
- **OBJ-3 (MINOR)**: 2026 citations unverified in-session (unresolved prior-art risk is confined to novelty framing, not correctness).
- **OBJ-4 (MINOR)**: `H_{Q₀} ≤ log Q₀ + 1` is re-checked in Python with a float tolerance; redundant given the exact Lean proof, and the tolerance is harmless at `Q₀ ≤ 24`.
- **OBJ-5 (MINOR)**: `report.json`/`lean_report.json` are author-generated artifacts; no independent third-party recompilation is available in this session. Internal consistency (axiom log tail, exact sample values I recomputed by hand) is fully coherent, so I find no evidence of fabrication.
- **OBJ-6 (MINOR)**: Corollary 5A is prose-only (disclosed); its density-existence argument is elementary.

No objection undermines any kernel-verified theorem, any constant, or the honesty of the PARTIAL scope.

```text
OPEN_OBJECTIONS: 0
VERDICT: PASS
```
