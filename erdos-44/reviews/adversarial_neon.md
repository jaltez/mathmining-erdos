# Blind Adversarial Review — Erdős #44 (cold subagent, DeepSeek V4.1 Flash)

Reviewer seat: cold subagent in a fresh context running DeepSeek V4.1 Flash (`opencode-go/deepseek-v4.1-flash`), not Gemini Neon. Scope: only the listed artifacts (SUBMISSION, LITERATURE, manifest, Lean file/upstream copy, checker/report files, experiment/script output, upstream statement/IsSidon definition, tools/check_lean.sh, tools/verify_gate.py); scratch work confined to `/tmp/opencode/e44/referee_sub/`.

# Referee Report — Erdős Problem #44, PARTIAL claim (`problems/erdos-44`)

**Scope:** Audited only the listed artifacts (SUBMISSION, LITERATURE, manifest, Lean file/upstream copy, checker/report files, experiment/script output, upstream statement/IsSidon definition, `tools/check_lean.sh`, `tools/verify_gate.py`). Scratch work was confined to `/tmp/opencode/e44/referee_sub/`. No repository files other than the permitted `verify/report.json` rewrite from running `check.py` were modified.

---

## 1. Statement fidelity — PASS

- I compared the target theorem in `problems/erdos-44/lean/Erdos44.lean` with the upstream file at commit `9097e2f9` (fetched from GitHub and compared byte-for-byte with `lean/UPSTREAM_44.lean`: identical), and compared the local `FormalConjecturesForMathlib/Combinatorics/Basic.lean` at that commit with the local file: identical.
- Expanding the Batteries `∀ᵉ` / `∃ᵉ` binders, upstream `Erdos44.erdos_44` has the form
  `∀ N ≥ 1, ∀ A ⊆ Icc 1 N, IsSidon A → ∀ ε > 0, ∃ M > N, ∃ B ⊆ Icc (N+1) M, IsSidon (A ∪ B) ∧ (1−ε)√M ≤ |A∪B|`.
  The target `Erdos44Quantitative.erdos_44_one_div_sqrt_two` has exactly the same hypotheses and quantifier order, the same `M > N` and `B ⊆ Icc (N+1) M`, the same `IsSidon` predicate on the Finset-coerced union, and only weakens the coefficient from `1−ε` to `1/√2−ε`. This is correctly labelled PARTIAL, not a solution.
- `IsSidon` is the upstream `Basic.lean` definition over ordered quadruples with doubles allowed; no wrong or weaker Sidon predicate was substituted. `A ∪ B : Finset ℕ` coerced to `Set ℕ` is equivalent to the upstream `A ∪ B : Set ℕ`.
- No degeneracy/loophole: `N ≥ 1`, `ε > 0` arbitrary (including very small and very large ε), `A` arbitrary finite Sidon subset of `[1,N]` including empty `A`, `M > N` explicit, `B` range explicit. `M,B` may depend on `N,A,ε` as intended. The stale `M = M(ε)` wording in the upstream docstring (and an EPD summary) is not in the formal Lean statement, and the target theorem does not exploit it.
- The Lean signature was not automatically type-matched to upstream because the manifest leaves `lean_upstream_import` / `lean_upstream_decl` empty; I verified the match manually line-by-line. This is not a defect for a deliberately weakened partial theorem, but worth noting.

## 2. Mathematical correctness — PASS

I checked the proof both by reading and by writing independent scratch computations:

- **Bose–Chowla (`exists_sidon_finset`)**: The Lean construction via `GaloisField p 2`, a generator `g` of the cyclic unit group, the discrete logarithms `e(x)`, and the set `bcSet` is sound. `gen_not_mem_range` correctly proves `g ∉ F_p`; `phi x = g+x` is nonzero and injective; `exists_exp` reduces arbitrary integer exponents mod `p²−1`; `bcSet_card = p` and range `< p²−1` (i.e. `≤ p²−2`) are correct. The four-point lemma and `bcSet_sidon` correctly avoid modular wraparound by starting from the given integer equality `i₁+i₂ = j₁+j₂`, expanding `(g+x₁)(g+y₁)=(g+x₂)(g+y₂)` in the 2-dimensional `F_p`-space, deriving equality of scalar sums and products, and applying the quadratic factorization. I independently implemented `GF(p²)` from scratch and verified the construction directly from its definition for primes through `257`: cardinality `p`, range, and Sidon property all passed.
- **Separated-block extension (`extend_separated`)**: With `t = L+3N+2`, `B0 = S+t`, `M = t+L = 2L+3N+2`, the range `[N+1,M]`, the strict separation inequalities `t > 2N` and `t > N+L`, and the 16-case `isSidon_union_of_separated` argument are all correct. In the mixed 2-A/2-B and 3-B/1-A cases the range inequalities give contradictions; in the mixed A/B cases the equal-sum relation converts to equal positive differences (using symmetry of `ndiff`) and contradicts the deletion filter via `sidon_diff_unique`. The cardinality injection argument for `Pdiff` (differences injective on the Sidon set `B0`) and `Psum` (sums injective with ordered-pair canonicalization) is valid; `|B0\B| ≤ 2|Pdiff|+2|Psum| ≤ 4|A|²`. In fact the sum-deletion condition is redundant because `b+b' ≥ 2t > 2N ≥ Σ(A)`, so the effective bound is even `2|A|²`; the stated `4|A|²` bound is safe. My own randomized test (500 trials, explicit arbitrary `N ≥ max A`, random Sidon `A,S`) passed all range, union-Sidon, and cardinality checks.
- **Prime choice and analytic inequality**: Bertrand applied to `n = max m 2 + 1` gives a prime `p > 8N²/ε`; `hkey` correctly combines `(1/√2)√M ≤ p + 3N/(4p) ≤ p+4N²`, `ε√M ≥ εp > 8N²`, and `|A∪B| ≥ p − 4N²` to reach the target. I independently re-derived and exact-checked the inequality chain for `N=1..30` across several `ε` values (including `ε > 1/√2`), and rechecked the concrete witnesses (`N=1,p=83,ε=1/10` and `N=13,p=3001,ε=1/2`) with exact `Fraction` arithmetic. All passed.
- The Gate 2 experiment script reran and produced output byte-for-byte identical to `experiments/separated_block_output.txt`; the quoted densities for `{1,2,4,8,13}` with Bose–Chowla (`0.6738, 0.6966, 0.7037`) and Erdős–Turán (`0.5273, 0.5107, 0.5027`) match the output.

## 3. Mechanical verification — PASS

- **Lean:** Ran
  `tools/check_lean.sh --file problems/erdos-44/lean/Erdos44.lean --theorem Erdos44Quantitative.erdos_44_one_div_sqrt_two --json /tmp/opencode/e44/referee_sub/lean_report.json --timeout 600`
  → `verdict: accepted`, `reason: ok`, `axioms: [propext, Classical.choice, Quot.sound]`, `error_lines: []`. Compilation exit status was success. I also independently re-scanned the source after comment stripping: no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, custom `axiom`, `unsafe`, or `debug` option. The theorem's `#print axioms` output contains only the three standard axioms. No signs of a loophole, custom axiom, or unsound declaration.
- **Independent Python checker:** Ran `python3 verify/check.py --self-test && python3 verify/check.py --verify` from `problems/erdos-44`; both exited 0, with `verdict: accepted`, `positive_control_passed: true`, `negative_controls_passed: true`, `independent_recomputation: true`. The checker uses only the standard library; no import or shared module from `experiments/`; decisions use integer and `Fraction` arithmetic. Floating point appears only in informational display fields (`density_float`, `asymptotic_sanity`), not in pass/fail decisions. Positive controls cover Bose–Chowla primes, concrete extensions, and exact density inequalities; six negative controls (corrupted Bose–Chowla duplicate, non-Sidon prefix, undeleted block, too-small shift, insufficient density budget, composite modulus) are all rejected. The written `verify/report.json` is consistent with the run.

## 4. Honesty, disclosures, citations — PASS (with minor notes)

- `claim: partial` is consistent across `manifest.json`, `SUBMISSION.md`, `LITERATURE.md`, and the Lean theorem; the write-up repeatedly states this does **not** solve/disprove Erdős #44 and that the coefficient is `1/√2`, not `1−ε`. No solution/priority claim is made in the main result; the “no new mathematics / no priority” disclaimers are explicit.
- Core external references were checked live and are real: Alexeev–Mixon arXiv:2510.19804 (authors/title/v2 date match), Balogh–Füredi–Roy arXiv:2103.15850 (match), Eberhard–Manners arXiv:2107.05744 (match), Niu arXiv:2604.25214 (withdrawn, match), O’Bryant arXiv:2606.28651 (match), Roth–Raviv–Tamo arXiv:1705.04560 (match), arXiv:2605.03274 (match). The EPD problem page and `x3657u` submission are live and match the described status/claims; erdosproblems.com/44 shows the quantifier-corrected statement. The Singer/classical citation is standard and not load-bearing for the Lean proof.
- **Minor citation defect:** `SUBMISSION.md` reference 6 credits “J. S. Prieto and the EPD site write-up”; the live EPD site says it is built/kept by Patrick White with Claude, and no Prieto attribution appears on the #44 page (J. S. Prieto is a real, unrelated EPD submitter elsewhere). `LITERATURE.md` does not mention Prieto. Also `LITERATURE.md` uses placeholder/abbreviated contextual IDs (`arXiv:2612.xxxxx`, `2611`, `2610`); those are not load-bearing.
- **AI disclosure / reviewer identity:** the manifest `tools_disclosure` (381 chars) and `SUBMISSION.md` honestly disclose DeepSeek V4.1 Flash as author/executor and explicitly disclose that the second “neon” review file was a same-family DeepSeek subagent, **not** Gemini Neon. This is honest and consistent, though it does not literally satisfy the repo’s separate cross-family-review convention; I could not inspect the review files themselves because they were outside the permitted audit set.

## 5. Objections

- **OBJ-1 (MINOR):** Citation attribution error in `SUBMISSION.md` reference 6 (“J. S. Prieto and the EPD site write-up”) and placeholder contextual arXiv IDs in `LITERATURE.md`; none affects the theorem or the load-bearing prior-art claims.
- **OBJ-2 (MINOR):** The phrase “first Lean 4 kernel-verified proof of any quantitative extension bound for #44” is stronger than what can be certified from the audited material (Javi Lopez’s cited Lean files formalize finite extension lemmas, and the claim is hedged by “to our knowledge” and explicit no-priority/no-new-math disclaimers). The statement that `verify/check.py` shares “no code” with `experiments/` is also mildly overstated for trivial helper idioms (`is_sidon`), though there is no import or shared module and the checker is functionally independent.
- **OBJ-3 (MINOR):** `density_ineq_exact` in `verify/check.py` is not a full decision procedure for negative `K` when `ε > 1/√2` (it returns `False` immediately on `K < 0`), despite the docstring saying “decide … exactly”; all actual calls use `K ≥ 0`, so no reported decision is affected.
- **OBJ-4 (MINOR):** `reviews/adversarial_neon.md` is disclosed to be a same-family DeepSeek review rather than Gemini Neon, so the literal cross-family pipeline convention is not met; the disclosure is truthful and the theorem’s correctness rests on the Lean kernel, not on reviewer family.

No FATAL or MAJOR objection was found. The kernel-verified partial theorem, its statement weakening, the checker, and the disclosure are sound.

OPEN_OBJECTIONS: 0
VERDICT: PASS
