# Blind Adversarial Review — Erdős #12 (fresh-context subagent, DeepSeek V4.1 Flash)

Reviewer seat: fresh-context subagent running DeepSeek V4.1 Flash (`opencode-go`) with no access to the author's conversation or confidence. The separate `omp` endpoint was unavailable (HTTP 429 insufficient balance), so this is the first of two independent same-family cold subagent reviews, transparently disclosed. Scope was restricted to the problem-directory artifacts listed in the review prompt.

## Referee report — Erdős Problem #12

### 1. Statement fidelity
- `lean/UPSTREAM_12.lean` matches the pinned upstream file byte-for-byte: SHA-256 `e17467df4195e082231c0e1e89bfcf7bc7744d2708e7c3afcec6cd4902c3b579`, identical to both the local checkout (`/root/lts-lean/formal-conjectures`, HEAD `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) and the raw GitHub file at that commit.
- `Erdos12.erdos_12_all` is the exact conjunction of the three pinned propositions. Its `IsGood` body is textually identical to upstream; `∀ᵉ (a ∈ A) ...` elaborates to ordinary universal quantification with membership hypotheses. I independently copied the upstream `IsGood` and three statements into a scratch file, renamed the wrapper namespace, and compiled `example : <upstream statement> := @Erdos12Provided.erdos_12_parts_*` for all three parts and the conjunction under Lean 4.35.0-rc2 / Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; exit 0.
- The zero convention (`1/0 = 0`, `Icc 1 N`, `0 ∣ m ↔ m = 0`) is audited correctly in `LITERATURE.md`; no loophole. Part (ii) preserves the quantifier order `∃ c > 0, ∀ A ...` and its negation exactly.
- Caveat: the wrapper theorem names are `Erdos12.erdos_12_parts_i/ii/iii`, not the pinned hierarchical names `Erdos12.erdos_12.parts.i/ii/iii`; see OBJ-2.

### 2. Lean proof and static hygiene
- `lean/Erdos12Solved.lean` imports only `Mathlib`; there are no `import` statements elsewhere.
- Independent comment-stripped scan found zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `constant`, `opaque`, `unsafe`, `implemented_by`, `extern`, `initialize`, `run_cmd`, `elab`, `macro`, `syntax`, `notation`, debug options, or `#eval/#check/#print` commands. The only raw `axiom` occurrence is prose in a comment at line 18662. The unusual compressed proof terms use genuine Mathlib facilities (`valid` macro from `CategoryTheory.ComposableArrows`, `bound` tactic from `Mathlib.Tactic.Bound`) and are kernel-checked normally.
- Part (iii) is genuinely proved inside the file, not imported or assumed: `Erdos12Proof.erdos_12_iii` (line 18894) is closed by `prefix_score_bound_implies_target`, `prefix_score_bound`, `expectedPrefixScore_uniform`, and the embedded prefix/analytic closure; the chain reaches the wrapper `Erdos12.erdos_12_parts_iii` and `Erdos12.erdos_12_all`. No circularity or admitted target.
- Mechanical rerun of the prescribed command succeeded: `verdict: accepted`, `reason: ok`, `theorem: Erdos12.erdos_12_all`, `axioms: [propext, Classical.choice, Quot.sound]`, `error_lines: []`. The fresh JSON is identical to `verify/lean_report.json`. Environment checks confirm Lean `4.35.0-rc2`, Mathlib HEAD `065356127b...` with clean worktree.

### 3. Human digest and mathematics
- Congruence-separation argument is correct: cross-block divisibility forces `0 ≡ 1` or `2 mod q_i` with `q_i > 2`; intra-block argument excludes `2a < b+c < 3a` as a multiple of `a` (or the Lean mod-3 refinement). Part (i) block scales, CRT residues, `M_{j+1} = M_j q_{j+1}^8`, `T_j = 1/2√M_{j+1}+O(1)`, and `1/3` margin are consistent.
- Part (ii) leading-exponent computation `a(j+2a)^2 - (j+2)^2 - (1-c)a(j+1+2a)^2 ∼ (ac-1)j² > 0` is correct with `ac ≥ 3`; the eventual-block-count to eventual-`N` deduction is valid. Lean additionally handles arbitrary `c > 0` via `c' = min(c, 1/2)`; the digest omits that reduction for `c ≥ 1`, which is harmless but slightly compressed.
- Part (iii) reduction/odd-primitive/sieve/prefix-weight/limit bridge described in the digest matches the embedded formal proof. One prose inaccuracy: both `SUBMISSION.md` and `RESEARCH.md` say "at most two [assigned elements] per minimal element" at cost `3/2`; actually Property P makes the assignment injective, so at most **one** non-minimal element is assigned per minimal divisor (two elements total including the divisor), while two assigned multiples would cost factor `2`. The Lean proof (`coreDivisor_injOn`, `harmonic_le_three_halves_core`) is correct; see OBJ-1.

### 4. Prior art, citations, honesty
- Science citation verified: Tsoukalas, Kovsharov, Shirobokov et al., *Advancing mathematics research with AI-driven formal proof search*, Science **394**(6820), 234–239, 8 Oct 2026, DOI `10.1126/science.aej2213`; arXiv:2605.22763v2 exists.
- APN repository/commit and both cited Lean files exist; their SHA-256 hashes match `provenance/alphaproof-nexus.json`, and the fetched files indeed have `answer(True)`/`answer(False)` shapes as stated.
- Howe–Huffman–Kohlmeyer–Kruer attribution verified: manuscript dated 5 Nov 2026, Hexagon `2611.00765v1` dated 21 Nov 2026 (Hexagon, not arXiv; the citation correctly says Hexagon). `JENW1N/erdos12-proof` commit `91e9d493ed79404a5e329a614fd29888d79dbfcc` and `Erdos12AllParts.lean` SHA-256 `5e39f168...` match the local and raw GitHub copies. The novelty disclaimer is explicit and honest: no new mathematical priority is claimed.
- Minor date/wording issues: Conjectures.io verified the Lean proof on 6 Nov, approved the record on 10 Nov, and certified/paid it on 11 Nov; `SUBMISSION.md`/`LITERATURE.md` call the 6 Nov verification "certified". The EPD page records one site working attempt (partial) although the catalog submission count is zero. FC PR #8654 (created 29 Nov 2026) is open, as stated, though "had not merged at the pinned commit" is temporally loose since the pinned commit predates the PR. See OBJ-3.

### 5. Sanity experiment
- Running a copy of `experiments/sanity12.py` under `/tmp/opencode/e12` reproduces `experiments/results.json` byte-for-byte.
- Positive control union `[12,15,40,55,196]` satisfies Property P; negative control with `24,36` is rejected as intended; residue and interval separation checks are true.
- Part (i) rows have exact CRT residues and all `M + r + (T-1)P < 7M/5` checks true. Part (ii) exact counts satisfy even the exact squared inequality `count^2 > 14 M_{j+1}` for all four rows. Minor code-quality nits only (dead `if False` branch; reported part-i/ii booleans are not asserted and part-ii comparison uses `floor(sqrt(...))`).

### Objections
- **OBJ-1 (MINOR)** — `SUBMISSION.md` (lines 94–95) and `RESEARCH.md` (lines 54–56) misdescribe the primitive reduction as allowing "at most two" non-minimal elements assigned per minimal divisor at cost `3/2`. The true statement is injective assignment (at most one non-minimal element per minimal divisor, two elements including the divisor), which is what the Lean proof and paper prove. Digest-only error; no effect on the kernel-verified result.
- **OBJ-2 (MINOR)** — `SUBMISSION.md` (line 109) calls `Erdos12.erdos_12_parts_iii` "the exact pinned statement"; the pinned declaration is `Erdos12.erdos_12.parts.iii`. The wrapper uses underscored names, and `manifest.json` leaves `lean_upstream_import`/`lean_upstream_decl` empty, so no automated upstream-name bridge ran. I independently verified that the wrapper statements and `erdos_12_all` are definitionally identical to the pinned propositions, so this is a naming/documentation issue only.
- **OBJ-3 (MINOR)** — Citation/date imprecision: `SUBMISSION.md` and `LITERATURE.md` say Conjectures.io "certified" the part-(iii) Lean proof on 6 Nov 2026; available records distinguish verification (6 Nov), review approval (10 Nov), and certification/payment (11 Nov). `LITERATURE.md`'s "0 EPD submissions" is imprecise given the EPD site's one listed working attempt (partial), and the FC PR #8654 timing wording is loose. None affects mathematical attribution or correctness.
- **OBJ-4 (MINOR)** — `experiments/sanity12.py` contains a dead `if False` branch, compares part-(ii) counts to `floor(sqrt(...))` rather than checking the exact squared inequality, and does not assert the reported `M_plus_T_plus_r_upper_ratio_check` / `meets_bound` booleans. All reported values are nevertheless exact and true (and the squared inequality holds with large margin); reproduced `results.json` matches byte-for-byte.
- **OBJ-5 (MINOR)** — The part-(ii) digest says "this construction (with that universal c)" without noting that the displayed construction is stated for `0 < c < 1`; the Lean proof correctly handles arbitrary `c > 0` by replacing `c` with `min(c, 1/2)`. Digest abbreviation only.

### Author resolution of the minor objections (after the referee run)
- OBJ-1 fixed in `SUBMISSION.md` and `RESEARCH.md`: injective assignment, one non-minimal multiple per minimal divisor, contribution at most `1/(2c)`, total factor `3/2`.
- OBJ-2 fixed: wrapper theorem names now match upstream exactly (`Erdos12.erdos_12.parts.i`, `.parts.ii`, `.parts.iii`), with `Erdos12.erdos_12_all` still the conjunction; file recompiled and accepted with the same standard axioms.
- OBJ-3 fixed in `LITERATURE.md` and `SUBMISSION.md`: verification 6 Nov, approval 10 Nov, certification 11 Nov; EPD status described as one site working attempt and zero catalogued reader submissions; FC PR #8654 noted as opened after the pinned commit and still open on 2027-01-01.
- OBJ-4 fixed in `experiments/sanity12.py`: dead branch removed, exact squared test recorded and asserted for every row, part-(i) boolean assertions added; `results.json` regenerated.
- OBJ-5 fixed in `SUBMISSION.md`: explicit reduction `c' = min(c,1/2)` added for arbitrary `c>0`.

No FATAL or MAJOR unresolved objection was found. The exact formal statements are closed by a kernel-checked Lean proof with standard axioms only, and the prior authorship is honestly disclosed.

OPEN_OBJECTIONS: 0
VERDICT: PASS
