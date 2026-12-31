# Blind Adversarial Referee Report (Gemini Neon) — Erdős Problem #25

**Target**: Claimed `PARTIAL` result on Erdős Problem #25 (*Incoherent Moment Domination & Non-Asymptotic Single-Scale Footprint Lower Bounds*)  
**Audited Artifacts**:
- Upstream statement: `FormalConjectures/ErdosProblems/25.lean`
- Claim & write-up: `problems/erdos-25/SUBMISSION.md`, `LITERATURE.md`, `RESEARCH.md`
- Formal proof & report: `problems/erdos-25/lean/Erdos25.lean`, `verify/lean_report.json`
- Independent checker & report: `problems/erdos-25/verify/check.py`, `verify/report.json`

---

## 1. Statement Fidelity & Formalization Loophole Audit

- **Verbatim Predicate Fidelity**:
  Upstream `FormalConjectures/ErdosProblems/25.lean` defines the delayed-sieve survivor set for strictly increasing positive `seq_n : ℕ → ℕ` and arbitrary `seq_a : ℕ → ℤ` as:
  ```lean
  { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) }
  ```
  In `lean/Erdos25.lean`, `Erdos25Footprint.delayedSiftedSet` is defined as:
  ```lean
  def delayedSiftedSet (Q : Finset ℕ) (a : ℕ → ℤ) : Set ℕ :=
    { x : ℕ | ∀ q ∈ Q, (x : ℤ) < q ∨ ¬((x : ℤ) ≡ a q [ZMOD (q : ℤ)]) }
  ```
  Because `StrictMono seq_n` is injective, restricting to any finite set `Q` of moduli with `a (seq_n i) = seq_a i` matches the upstream predicate verbatim, with no `ℕ`-subtraction loopholes, no `sSup ∅ = 0` traps, no precedence/quantifier defects, and no hidden coherence assumption on `a : ℕ → ℤ`.
- **Dyadic Condition**: On `ℕ`, `Q₀ ≤ 2 * q ∧ q ≤ Q₀` is exact and equivalent to `q ∈ [⌈Q₀/2⌉, Q₀]` for both even and odd `Q₀ ≥ 1`.
- **Edge & Boundary Cases**:
  - `Q = ∅`: `lcmAll ∅ = 1 > 0`, `periodicDensity ∅ a = 0`, `∅.sup id = 0`. `moment_one_eq`, `moment_domination` (including `k = 0`), `cauchy_schwarz_footprint`, `divisor_truncated_footprint` (`Q' = ∅`), and `delayedSiftedSet_eq_eventually` (`0 ≤ x`) all hold cleanly. `SUBMISSION.md` and `RESEARCH.md` explicitly state the convention `max(∅) = 0` matching `Q.sup id`, and `single_scale_footprint_harmonic` / `single_scale_footprint_log` explicitly require `Q.Nonempty`.
  - `Q₀ = 1`: Forces `Q = {1}`, `δ = 1`, `H_1 = 1 = log 1 + 1`, giving `1/16 ≤ 1 = periodicDensity {1} a`.
  - `|Q| = 1`: `Q = {q}` with `Q₀ ≤ 2q ∧ q ≤ Q₀` gives `periodicDensity {q} a = 1/q ≥ 1/Q₀ ≥ 1 / (16 Q₀² H_{Q₀})`.
  - Negative and out-of-range residues `a(q) ∈ ℤ`: Properly reduced via Euclidean `Int.emod` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`) in `card_modEq_range`, and via `Int.modEq_iff_dvd` in `card_inter_modEq_le`.
- **Hypotheses on Corollary 5A**: Both `SUBMISSION.md` and `RESEARCH.md` explicitly state `Q ⊂ ℕ_{>0}` finite (guaranteeing `L = lcm(Q) > 0`) for the `L`-periodic density equality `1 - μ(Q, a)`, and explicitly condition the bound `1 - μ(Q, a) ≤ 1 - δ² / (16 (log Q₀ + 1))` on the nonempty dyadic hypotheses of Theorem 4.

---

## 2. Mathematical Correctness of Theorems 1–5, Corollary 5A, and Sharpness Remark

- **Lemma 1 (`card_modEq_range`, `card_inter_modEq_le`, `card_inter_modEq_zero`)**: **Verified.** Explicit bijection `k ↦ k * M + r0` gives exact count `L / M` when `0 < M` and `M ∣ L`; any nonempty congruence intersection embeds into a single residue class modulo `lcm(f)` via `x0 - x`, with exact cardinality `L / lcm(f)` at `a ≡ 0`.
- **Theorem 1 (`moment_one_eq`, `moment_domination`, `moment_two_zero_eq`)**: **Verified.** Expanding `(mult Q a x)^k` over `Fintype.piFinset (fun _ : Fin k => Q)` and applying Lemma 1 termwise rigorously establishes exact first-moment invariance, all-order moment domination `E[f_{Q,a}^k] ≤ E[f_{Q,0}^k]` for all `k : ℕ` and arbitrary `a : ℕ → ℤ`, and the exact coherent second moment `∑_{q,r ∈ Q} 1 / lcm(q, r)`.
- **Theorem 2 (`cauchy_schwarz_footprint`)**: **Verified.** Period-invariance (`unionCard_mul`, `periodicDensity_eq_of_dvd`) implies monotonicity `periodicDensity Q' a ≤ periodicDensity Q a` for `Q' ⊆ Q`; discrete Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) on the covered support `S` combined with Theorem 1 (`k = 1, 2`) yields `(∑_{q ∈ Q'} 1/q)^2 ≤ periodicDensity Q a * ∑_{q,r ∈ Q'} 1 / lcm(q, r)`.
- **Theorem 3 (`sum_inv_lcm_le`, `divisor_truncated_footprint`)**: **Verified.** Exact constant `4` checked: `1/lcm(q,r) = gcd(q,r)/(qr) ≤ (4/Q₀²) gcd(q,r)`; `∑_{q,r ∈ Q'} gcd(q,r) = ∑_{d=1}^{Q₀} φ(d) c(d)^2 ≤ Q₀ ∑_{q ∈ Q'} τ(q) ≤ Q₀ |Q'| T` via `Nat.sum_totient`, `Nat.totient_le`, and `c(d) ≤ ⌊Q₀/d⌋`; hence `∑_{q,r ∈ Q'} 1/lcm(q,r) ≤ 4 |Q'| T / Q₀`, and combined with `∑_{q ∈ Q'} 1/q ≥ |Q'| / Q₀` and Theorem 2 this gives `μ(Q, a) ≥ |Q'| / (4 Q₀ T)`.
- **Theorem 4 (`single_scale_footprint_harmonic`, `single_scale_footprint_log`)**: **Verified.** Double-counting divisors gives `∑_{q=1}^{Q₀} τ(q) ≤ Q₀ H_{Q₀}`; Markov truncation at `T = 2 Q₀ H_{Q₀} / |Q|` forces `|Q'| ≥ |Q|/2`, giving constant `2 × 4 × 2 = 16` and `μ(Q, a) ≥ δ² / (16 H_{Q₀})`. Induction using `1/(k+2) = 1 - (k+1)/(k+2) ≤ log((k+2)/(k+1))` proves `H_{Q₀} ≤ log Q₀ + 1` for all `Q₀ ≥ 1`, giving `μ(Q, a) ≥ δ² / (16 (log Q₀ + 1))`.
- **Theorem 5 (`delayedSiftedSet_eq_eventually`) & Corollary 5A (prose)**: **Verified.** Pointwise equivalence for `x ≥ Q.sup id` is Lean-formalized; Corollary 5A is clearly marked `[a: elementary-rigorous, prose]` (not Lean-formalized) and is sound: finite modification of an `L`-periodic set (`Q ⊂ ℕ_{>0}` finite) preserves natural density `1 - μ(Q, a)` and therefore logarithmic density.
- **Turán (1934) Sharpness Remark (`[b: modulo Turán 1934]`)**: **Verified.** Properly separated from Lean-verified claims, accurately cites Turán (1934), and states the valid `δ ≫ (log log Q₀)^{-1/2 + η}` regime condition.

---

## 3. Mechanical Verification & Independent Checker Integrity

- **Lean 4 Proof (`lean/Erdos25.lean` & `verify/lean_report.json`)**:
  - Static inspection confirms zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.
  - `verify/lean_report.json` records `verdict: "accepted"`, `error_lines: []`, theorem `Erdos25Footprint.erdos_25_all_headline`, and axioms strictly `["propext", "Classical.choice", "Quot.sound"]`. All 9 headline/core theorems (`moment_one_eq`, `moment_domination`, `moment_two_zero_eq`, `cauchy_schwarz_footprint`, `sum_inv_lcm_le`, `divisor_truncated_footprint`, `single_scale_footprint_harmonic`, `single_scale_footprint_log`, `delayedSiftedSet_eq_eventually`) are kernel-checked either as direct conjuncts of `erdos_25_all_headline` or as its transitive proof dependencies.
  - Both sections of `SUBMISSION.md` ("Reproducibility & Mechanical Verification" and "AI & Verification Disclosure") accurately disclose that `lean/Erdos25.lean` uses targeted Mathlib imports inside the `google-deepmind/formal-conjectures` environment and matches `FormalConjectures.ErdosProblems.«25»`'s predicate verbatim without directly importing `25.lean`.
- **Independent Python Checker (`verify/check.py` & `verify/report.json`)**:
  - Shares no code with `experiments/`.
  - All 15 dyadic families / 105 residue assignments (including 49 verified pairwise-incoherent assignments via `not is_pairwise_coherent(Q, a)` and negative residues) are verified in exact `fractions.Fraction` arithmetic via two genuinely independent methods (`direct_period_stats` on `[0, lcm(Q))` vs `crt_moments_exact` via iterated CRT over `Q^k` for `k = 1, 2, 3`), plus exact integer verification of the Euler totient `gcd` identity.
  - `independently_recompute_experiment_rows` asserts `experiments/results.json` exists, recomputes all 4 `large_thm3_checks` rows (`Q₀ = 50, 100, 200, 500`) in exact `Fraction` via `exact_sum_inv_lcm_totient` checking `s2_exact <= ub_exact` with zero floating-point tolerance, and recomputes all 6 `exact_cases` Theorem 4 bounds from `(Q₀, |Q|)`. This matches both `verify/check.py`'s docstring and `SUBMISSION.md` verbatim.
  - All 5 positive controls (including genuinely incoherent negative-residue `{4: -4, 6: -5, 8: 2}`) and all 4 negative controls (reversed moment domination, non-dyadic modulus, false divisor cap, delayed-cutoff violation) are substantive and pass (`verify/report.json`: `verdict: "accepted"`).

---

## 4. Scope, Quantitative Precision, Epistemic Tags & Citation Hygiene

- **Scope**: Honestly claimed as `PARTIAL`; full incoherent Erdős #25 is explicitly stated to remain open.
- **Quantitative Precision**: The single-scale obstruction (`δ ≫ (log Q₀)^{-C} ⟹ μ(Q, a) ≫ (log Q₀)^{-(2C+1)}`, ruling out super-polynomial decay in `(log Q₀)^{-1}`) is exact, and the wall diagnosis honestly notes that `(log Q₀)^{-1}` remains summable across doubly-exponential scales `Q_{0,j} = 2^{2^j}`.
- **Epistemic Tags & Citations**: All epistemic tags (`[a, Lean 4 kernel-verified]`, `[a, prose]`, `[b: modulo Turán 1934]`) are accurate and consistent across `SUBMISSION.md`, `RESEARCH.md`, and `LITERATURE.md`. All citations (Davenport–Erdős 1951, Turán 1934 with DOI `10.1112/jlms/s1-9.4.274`, Erdős 1995, Bloom's `erdosproblems.com/25` and `/486` linking S. Wang 2026's GitHub PDF, Chojecki 2026, Osorio Oviedo `royim7`) are portable, verified, and free of unverified claims.

---

OPEN_OBJECTIONS: 0
VERDICT: PASS
