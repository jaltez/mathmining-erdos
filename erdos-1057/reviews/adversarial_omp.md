# Blind Adversarial Review — Erdős Problem #1057 (`adversarial_omp.md`)

Reviewer: `omp` / DeepSeek Flash (cold, adversarial). Date: 2027-01-02.
Scope: `/mnt/w/pods/mathmining/problems/erdos-1057/` only, plus independent re-runs and external source checks needed to audit the claimed hashes, prior art, and statement bridge.

## 1. Independent checks performed

- **Hashes, sizes, counts (all verified):**
  - `lean/Erdos1057Solved.lean`: 393,157 lines, 17,720,204 bytes, SHA-256 `1ff0d316ae484eb96a846b53eb38069fdbabb384cb806eaa5aa500cd7eb1060c` — matches `SUBMISSION.md` and `RESEARCH.md`.
  - `lean/UPSTREAM_1057.lean`: 115 lines, 3,784 bytes, SHA-256 `b745b583e5bca11bdfdc85ff32e7ba32c26f1762af0fc0c07cd90912b34bfc39` — matches `SUBMISSION.md` and is byte-identical to `FormalConjectures/ErdosProblems/1057.lean` at FC `9097e2f9`.
  - `lean/UPSTREAM_Carmichael.lean`: 37 lines, 1,021 bytes, SHA-256 `ba4b97709516e66296b989b826d1d3f4e2989ba0ebce323f25d3baefd2c0ad51` — matches `SUBMISSION.md` and is byte-identical to `FormalConjecturesForMathlib/NumberTheory/Carmichael.lean` at FC `9097e2f9`.
  - Downloaded `JENW1N/erdos1057-lean` `standalone/Challenge.lean` at commit `fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3`: 17,716,380 bytes, SHA-256 `20df80a9cba8503fe6cfceeccc6de2e7b7db94beb0532eed064ca1e2a65ff667` — matches `LITERATURE.md` and `SUBMISSION.md` exactly.
- **Full upstream diff audited:** `diff -u` between the pinned upstream `Challenge.lean` and `lean/Erdos1057Solved.lean` is only 212 diff lines: header/import/definition replacement, all **17** `fcTypeOfName% "Erdos1057.erdos_1057"` occurrences replaced by the same explicit `True ↔ Tendsto ...` proposition, and the 3-line `Erdos1057.erdos_1057_solution` wrapper appended. No proof line was changed.
- **Statement fidelity / bridge re-run:** Executed
  `cd /root/lts-lean/formal-conjectures && ~/.elan/bin/lake env lean /mnt/w/pods/mathmining/problems/erdos-1057/verify/statement_bridge.lean`
  at FC HEAD `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean `v4.33.1`): exit code 0, all three `rfl` examples accepted. This verifies definitional equality of `IsCarmichael`, `Erdos1057.carmichaelCounting`, and the target proposition with the upstream declarations/`type_of% @Erdos1057.erdos_1057`.
- **Standalone theorem statement checked directly:** `lean/Erdos1057Solved.lean` defines `IsCarmichael` at line 31 and `Erdos1057.carmichaelCounting` at line 40 verbatim from upstream, and states `Erdos1057.erdos_1057_solution : Filter.Tendsto (fun x : ℝ ↦ Real.log (carmichaelCounting x) / Real.log x) Filter.atTop (nhds 1)` at lines 393152–393155, proved by `Bounty.target.mp True.intro`. Upstream theorem type is the same proposition. No `True ↔` loophole remains in the final theorem.
- **Mechanical report audit:** `verify/lean_report.json` reports `verdict: accepted`, theorem `Erdos1057.erdos_1057_solution`, axioms exactly `[propext, Classical.choice, Quot.sound]`, `error_lines: []`. Its `log_tail` warning-location fingerprint matches the current file exactly at lines 386750 (`if_pos`), 387156–387173 (`dif_pos`/`if_pos`), 388129–388136 (`dif_neg`/`dif_pos`/`if_neg`), 389988 (`if_neg`), 391430/391433 (`if_true`/`if_false`). This strongly corroborates that the report was generated from this exact 393,157-line artifact.
- **Static audit:** No `sorry`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option debug.`, `opaque`, `trustCompiler`, `ofReduceBool`, `run_cmd`, `elab`, `macro`, or custom `axiom` declaration. No alias/notation or shadowing construct modifies the final theorem's statement. Only one `import Mathlib`.
- **Computational sanity re-run:** `python3 experiments/sanity1057.py` exits 0 and rewrites the same JSON: exhaustive literal-definition vs Korselt equivalence for `0 ≤ n ≤ 50,000` with zero mismatches; 43 Carmichael numbers up to `10^6` each re-checked literally plus neighbors `c±1`; first ten correct; counts `C(10^3)=1, C(10^4)=7, C(10^5)=16, C(10^6)=43`; log ratios `0.0, 0.211275, 0.240824, 0.272245`; all positive/negative controls pass.
- **Prior-art/reference spot checks:** arXiv API confirms `2612.25606v2` (Granville with Claude, submitted 2026-12-15, updated 2026-12-18), `2211.09641v1` (Lichtman), and all seven listed 2026 Carmichael papers exist with matching titles/authors/dates. GitHub API confirms PR `TheJustinSunPrize/awards#4874` is open, unmerged, created 2026-10-08, updated 2026-10-10, and commit `fd7bc2c...` exists with the stated standalone file hash. Upstream `AUTHORS.md` confirms solver/formalization attribution. `erdosproblemaday.com/problem/1057` currently shows `OPEN`, database updated `2025-09-28`, July 29, 2026 `PARTIAL` working report with `C(10^9)=646`.
- **Disclosure:** `manifest.json` `tools_disclosure` length is 366 characters (≤ 400), accurately distinguishes prior mathematical authors from the bundle's adaptation/verification role and discloses AI tools. No original mathematical discovery or priority is claimed.

## 2. Objections

**OBJ-1 (MINOR) — One wrong cited line number in `RESEARCH.md`.**
`RESEARCH.md` line 41 says "`actual_zero_free` (lines 354511, 356150)". Line 354511 is `theorem actual_zero_free`; line 356150 is `theorem target_of_actual_zero_free_and_candidate_half_active_blocks`, not `actual_zero_free`. The mathematical claim is correct, but the second line citation is mislabeled. `SUBMISSION.md` only cites the correct line 354511.

**OBJ-2 (MINOR) — Second line-labeled declaration mismatch and exponent-version conflation in `RESEARCH.md`.**
`RESEARCH.md` line 48 labels `WideSmoothShiftedPrimeSupply` with "(lines 249057, 249094)": line 249057 is the definition; line 249094 is `theorem wide_smooth_supply_rescaled` taking `WideSmoothShiftedPrimeSupply` as a hypothesis, not the definition itself. Also line 42 lists `wideAmbientPrimeCancellation_of_zero_free` at lines 260808 and 355155 under the `95/96` exponent discussion, but line 260808 is the earlier `PrimitiveZeroFreeHalfPlane` → `31/32` version; the `95/96` `PrimitiveZeroFreeRightOf (23/24)` version used by the final proof is line 355155. These are documentation precision issues only; `SUBMISSION.md` cites the correct load-bearing lines and the proof file is intact.

**OBJ-3 (MINOR) — Literal "zero occurrences of `admit`" static-hygiene wording is imprecise.**
There are five occurrences of the English word `admit` inside comments (lines 181556, 193137, 333468, 380505, 380602) and one comment mention of `axiom` (line 171910). None is a Lean tactic, command, declaration, or `sorry`/`admit` execution; the kernel axiom report remains `[propext, Classical.choice, Quot.sound]`. However, the statement in `SUBMISSION.md` line 59 that static lint confirmed "zero occurrences of `sorry`, `admit`, ..." is literally false for a raw grep and would trip a comment-blind token linter. Rewording those five prose comments (and/or the comment at 171910) removes any gate-lint ambiguity without touching proofs.

**OBJ-4 (MINOR) — Bridge tests the expanded expressions, not a joint compilation with the standalone file.**
`verify/statement_bridge.lean` imports only pinned `FormalConjectures.ErdosProblems.«1057»` and checks the explicit expressions against upstream declarations, rather than importing `Erdos1057Solved.lean` and comparing its in-scope declarations directly. Because the standalone file's definitions and theorem statement were byte-checked against the upstream source and the full diff shows no other changes, this is not a gap in the claim; it is only a slight wording overstatement in `SUBMISSION.md` ("our standalone ... are definitionally equal") about what the single bridge file directly proves.

No FATAL or MAJOR defects found: the exact intended Erdős #1057 statement is proved, the adaptation from prior work is faithful and documented, the kernel/axiom evidence is internally consistent with the exact file, and all computational controls pass.

OPEN_OBJECTIONS: 0
VERDICT: PASS
