# Blind Adversarial Review — Erdős #44 (DeepSeek Flash via omp)

Reviewer seat: DeepSeek Flash (`omp`, blind, cold context, `--no-context-files --no-rules --no-skills`, read+bash tools). Scope: only the listed artifacts; no HANDOFF.md, RESEARCH.md, data/, scouting/, git history, or other problem directories.

# Blind Adversarial Referee Report — Erdős Problem #44 (PARTIAL claim)

## 1. Statement fidelity
- Upstream `Erdos44.erdos_44` (read directly at `/root/lts-lean/formal-conjectures/.../44.lean`) uses `IsSidon` = the standard B₂ pair-sum condition (checked in `FormalConjecturesForMathlib/Combinatorics/Basic.lean:68`), `∀ᵉ N≥1, A⊆Icc 1 N, IsSidon A, ε>0, ∃ᵉ M>N, B⊆Icc (N+1) M, IsSidon (A∪B), (1−ε)√M ≤ (A∪B).card`, still `sorry` upstream. The audited theorem is literally the same shape with coefficient `1/√2 − ε`; quantifiers, disjoint-range structure, and Sidon predicate all match. No degeneracy: `N ≥ 1` is a hypothesis, `A = ∅` is allowed (non-vacuous — the conclusion is then the pure Bose–Chowla density bound, true and hard). `M > N` and `B ⊆ Icc (N+1) M` block the trivial small-`M` cheat. The PARTIAL framing (claim `partial` in manifest, stated in SUBMISSION, notes, and theorem name) is consistent everywhere; no overclaim of density 1−ε.

## 2. Mathematical correctness (independently recomputed)
- **Bose–Chowla:** I rebuilt GF(p²) as F_p[x]/(x²−d) (d a nonsquare), found a generator by exhaustive enumeration, took discrete logs of θ+x, and brute-force verified the B₂ property for p = 3,5,7,11,13,83: all Sidon, |S|=p, S ⊆ [0,p²−2]. The Lean four-point lemma (equal sum + equal product in a field ⇒ equal unordered pair; the θ-not-scalar argument forcing x₁+y₁=x₂+y₂ and x₁y₁=x₂y₂) is correct as written.
- **Separated-block deletion:** the 16-case union-Sidon proof covers all (A/B)-type splits; the three "trivial" range cases are genuinely contradictory (B-elements ≥ t > 2N ≥ A-sums). The cardinality bound |S| ≤ |B| + 4|A|² is sound: deletion pairs map injectively into D(A)/Σ(A) (injection via Sidon uniqueness of B₀ — Psum permits q₁≤q₂ including doubles, handled correctly by `sidon_sum_unique`), and every deleted element is the endpoint of a deletion pair (the sum-condition includes b′=b, so single elements with b+b∈Σ(A) are captured). Recomputed independently: N=13, A={1,2,4,8,13}, p=101 → t=10240, |B|=81, |A∪B|=86, A∪B Sidon, range and budget satisfied — matches `report.json` exactly.
- **Analytic chain** (exact `Fraction`/integer-sqrt arithmetic, my own script): M=2p²+3N−2 satisfies p² ≤ M ≤ 2p²+3N; M/2 ≤ (p+3N/(4p))²; 8N² < εp; 3N/(4p) ≤ 4N² (needs N≥1, p≥3 — both derived); final step (1/√2−ε)√M ≤ p−4N² ≤ |A∪B| verified by exact squaring for (N=13, p=3001, ε=1/2) and (N=1, p=83, ε=1/10), and directly for the concrete witness (N=13, p=101, ε=1/8: 86 ≥ (1/√2−1/8)√20439). All pass. My initial failing case (p=101, ε=1/8 via the proof chain) was my own test error — it violates the theorem's own prime-selection hypothesis 8N²<εp; the Lean proof selects p by Bertrand after that hypothesis, so no gap. Case coverage: 100% — no case splits left implicit; the kernel closes everything.

## 3. Mechanical verification (re-run by me)
- `tools/check_lean.sh ... --json /tmp/omp_lean_report.json --timeout 600`: **verdict accepted**, axioms exactly `[propext, Classical.choice, Quot.sound]`, `error_lines: []`, no sorry-admonition. Matches the on-disk `verify/lean_report.json`. Static lint in the script strips comments before scanning and forbids `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/debug options; the script compiles the file inside the pinned formal-conjectures checkout, so `IsSidon` and imports are the real upstream ones (no custom `Fact`/`IsSidon` shadowing possible).
- `verify/check.py --self-test` and `--verify`: both pass (positive controls p=3..257, extension witnesses, exact density decisions; six negative controls all rejected). Circularity: `check.py` imports only stdlib, nothing from `experiments/`, and uses an independent F_p[x]/(x²−d) implementation rather than the Lean construction's logic. Floating point appears only in display fields (`density_float`, `asymptotic_sanity`); every accept/reject decision uses exact `Fraction`/integer squaring. The `eps*sqrt(2) ≥ 1` shortcut branch is the legitimate trivial case (1/√2−ε ≤ 0 ⇒ LHS ≤ 0 ≤ card).

## 4. Closing step
Finite-to-all-n transition is uniform, not per-instance: Bertrand (`Nat.exists_prime_lt_and_le_two_mul` on max(m,2)+1) supplies p > max(2, 8N²/ε) for every N≥1, ε>0, and every inequality afterward is uniform in p — kernel-verified, no asymptotic hand-waving, no boundary gap (N=1, A={1} exercised numerically).

## 5. Citations / honesty
- Singer 1938 (Trans. AMS 43, 377–385), Balogh–Füredi–Roy (arXiv:2103.15850), Eberhard–Manners (arXiv:2107.05744), and erdosproblems.com/44 are real and correctly described; the Bose–Chowla construction is standard folklore, and the submission explicitly disclaims novelty and priority. AI disclosure and reviewer identity (DeepSeek-family, disclosed same-family) are honest; reviewer files were out of scope.

## Objections
- **OBJ-1 (MINOR):** External citations `arXiv:2510.19804` (Alexeev–Mixon), the EPD submission `x3657u`, and the erdosproblemaday links could not be verified (network unavailable). Not load-bearing: they only contextualize the known frontier of a folklore result and support no step of the proof.
- **OBJ-2 (MINOR):** The proof's finite-witness density for small p (e.g. 0.6015 for N=13, p=101 at ε=1/8) can undershoot 1/√2 for fixed finite parameters; this is inherent to the theorem (√M < 2p for small p) and fully covered by the ε-dependence, but a careless reader of the experiment table could mistake per-instance densities for the asymptotic constant. Presentation-level only.
- **OBJ-3 (MINOR):** `verify/check.py` embeds a static source audit of the Lean file (token greps) inside the same tool that reports the verdict; this is hygiene only and fully redundant with the kernel compile and axiom audit, so no trust is placed in it. Cosmetic separation of concerns, not a control weakness.

No FATAL or MAJOR objections. The result is a genuine, kernel-verified, strictly weaker partial statement, honestly labeled PARTIAL.

```text
> (Round 1, superseded below) OPEN_OBJECTIONS: 0
> (Round 1, superseded below) VERDICT: PASS
```

---

# ROUND 2 (2027-01-01 density-one update for |A| ≤ 2)

Reviewer seat: DeepSeek Flash (`omp`, blind, cold context, `--no-context-files --no-rules --no-skills`, read+bash tools, thinking medium). Scope: current artifacts only; old Round 1 report above predates the density-one update.

# Blind Adversarial Referee Report — Erdős Problem #44 (PARTIAL claim, density-one for |A| ≤ 2)

## 1. Statement Fidelity & Loophole Check

- Upstream `Erdos44.erdos_44` (read in full at `/root/lts-lean/formal-conjectures/.../44.lean`): quantifier shape `∀ N≥1, ∀ A⊆Icc 1 N, IsSidon A, ∀ ε>0, ∃ M>N, ∃ B⊆Icc (N+1) M, IsSidon (A∪B) ∧ (1−ε)√M ≤ (A∪B).card`. Both audited theorems replicate this shape verbatim (implicit vs. explicit binders, `Real.sqrt (M:ℝ)` vs `Real.sqrt M` — same term). **Exact-type match confirmed for theorem (1); theorem (2) is theorem (1)'s statement with the honest extra hypothesis `A.card ≤ 2`** — a genuine restriction, no weakening of the conclusion.
- `IsSidon` (upstream `Combinatorics/Basic.lean:68-69`) is the standard B₂ definition including doubles; identical usage in both theorems. No exotic definition.
- Loophole hunt: ε > 1 makes `(1−ε)√M ≤ card` trivially true — but this is inherited verbatim from the upstream statement, not introduced. No `n=0` degeneracy (N ≥ 1 is a hypothesis, used in `exists_prime_density_one`). The |A| ≤ 2 restriction is non-vacuous content (covers ∅, singleton, pairs) and is explicitly flagged as known mathematics.
- **No loopholes found.**

## 2. Mathematical Correctness of the Density-One Proof (lines 799–1395, read in full)

- **`ModSidon` / `bcSet_modSidon`**: modular congruence of exponents transfers to equal `g`-powers, then the same four-point argument (`e_sum_pow_eq`, which correctly uses that `g` is not a scalar via `gen_not_mem_range`) gives the unordered-pair conclusion. Sound.
- **`bcSet_diff_cover`**: for `0 < d < p+1`, `(p+1) ∤ d` (since `d < p+1`, `d > 0`), so `g^d` is not scalar (`pow_not_mem_range_of_not_dvd`: `g^d·(g^d)^{p−1}=1` ⇒ `p²−1 | d(p−1)` ⇒ `(p+1) | d`, contradiction). The map `(x,y) ↦ x − g^d·y` from `(ZMod p)²` (card p²) to `K p` (card p²) is injective (non-scalar slope argument, correct), hence surjective; solving for `x − g^d y = g(g^d − 1)` gives `phi x = g^d·phi y`, i.e. `e(x) ≡ d + e(y) (mod p²−1)`. Sound.
- **`shift_contains_pair`**: with `d = a₂ − a₁ ≤ N` and `2N+2 < p`, indeed `0 < d < p+1`; `t = a₁ + V − s` with `s = e(y) < V` puts `a₁` and `a₂` in the shifted image. All index shifts verified (`(d+s)+t = a₂+V` checks out).
- **`card_filter_le_of_modSidon`**: distinct ordered pairs in `D.offDiag` have distinct integer differences (a − b = c − d ⇒ a + d ≡ c + b mod V ⇒ ModSidon ⇒ a=c ∧ d=b, the second disjunct contradicts a≠b in offDiag), mapping injectively into `[−N, N]` of size 2N+1 ⇒ |D| ≤ 2N+1 (via the offDiag cardinality + contradiction argument; the odd-looking `hbig` is a legitimate contradiction derivation inside `by_contra`). Sound.
- **Final chain**: `A ⊆ S` (translate), `B = S.filter (N < ·)`, `A∪B ⊆ S` Sidon by `isSidon_mono`, disjointness from `x ≤ N < y`, |A∪B| ≥ p − (2N+1); √M ≤ p since M = p²−2; ε ≤ 1 case: (1−ε)√M ≤ (1−ε)p ≤ p − (2N+1) using εp > 2N+1 from `exists_prime_density_one` (Bertrand, correctly applied); ε > 1 case trivially nonpositive LHS. All steps checked by hand. **No "clearly"/"similarly" gaps, case splits complete (∅/singleton/pair, ε≤1/ε>1).**

### Independent recomputation (my own from-scratch Python, exact arithmetic)
Fresh GF(p)[x]/(x²−d) Bose–Chowla at p = 211 (generator (1,5), |S| = 211, all 211·212/2 = 22366 unordered pair sums distinct ⇒ Sidon), modular translate for pairs {1,4}, {1,9}, {3,7}, {10,3}, N = 10: shift contains both elements, |low| = 2 ≤ 2N+1, B ⊆ [11, 44519], |A∪B| = 211, and exact check `(1−ε)²M = 189.90² ≈ 36061 ≤ 211²` — **all pass**, agreeing with `verify/check.py`'s witness (p = 211, N = 10).

## 3. Mechanical Verification (all executed during this audit)

- `tools/check_lean.sh --file ... --theorem Erdos44Quantitative.erdos_44_density_one_of_card_le_two --json /tmp/omp_lean_report2.json --timeout 600` → **`verdict: accepted`, axioms exactly `[propext, Classical.choice, Quot.sound]`, `error_lines: []`** (fresh run, not just the stored report). Only linter *warnings* (letI style, unused `hN` in the 1/√2 theorem) — cosmetic.
- Static grep of `lean/Erdos44.lean`: **zero `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option`**. The `sorry`s found are only in `lean/UPSTREAM_44.lean`, the verbatim copy of the open upstream conjecture — expected and correctly labeled.
- `python3 verify/check.py --self-test && python3 verify/check.py --verify` → **`verdict: accepted`**, all 7 positive controls and all 7 negative controls pass, including the new `density_one_budget_rejected`. Checker audit: stdlib-only, exact `Fraction` squaring for both density decisions, **no floats, no imports from `experiments/`, no reuse of search logic** (independent F_p[x]/(x²−d) BC implementation), and it cross-checks the Lean source text for the expected declarations. No circularity.

## 4. Honesty / Positioning

- `manifest.json` `claim: "partial"`; SUBMISSION.md, LITERATURE.md all say PARTIAL; explicit "no novelty for the statement, no priority claim, |A|≤2 mathematics is known (EPD write-up), what's new is the Lean kernel verification". The stronger claim (arbitrary A) is explicitly left open. Disclosure of AI authorship and blind-review setup is detailed and does not overstate. References include concrete verifiable identifiers; the unverifiable-by-me items (EPD submission x3657u, live site statuses) are described as live checks with dates and are positioned as prior art *against* the claim, not support for a solution — no phantom citations load-bearing for the result.

## Objections

- **OBJ-1 (MINOR):** The |A| ≤ 2 result is known mathematics; the contribution is formalization only. Disclosed explicitly, so not an integrity issue, but caps the significance.
- **OBJ-2 (MINOR):** In `card_filter_le_of_modSidon`, the proof of `hsub` leaves a dead `ring_nf` alternative comment and derives the contradiction through a roundabout `hbig`; style only, kernel-verified.
- **OBJ-3 (MINOR):** Linter warnings (`letI` suggestion, unused `hN` binder in `erdos_44_one_div_sqrt_two`) remain in the source; no effect on correctness.
- **OBJ-4 (MINOR):** The ε > 1 degenerate branch of the conclusion is trivially true; inherited from the upstream statement, not a loophole introduced by this bundle, but worth noting that the theorem is only meaningful for ε < 1.

No FATAL or MAJOR objections. Statement fidelity, all load-bearing inequalities, the prime/shift construction, the cardinality bound, and the final analytic step were independently verified; mechanical verification reproduced fresh with clean axioms.

OPEN_OBJECTIONS: 0
VERDICT: PASS
