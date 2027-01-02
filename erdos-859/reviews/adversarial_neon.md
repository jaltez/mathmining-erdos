# Blind Adversarial Review — Erdős #859 (Seat A, file seat)

Reviewer seat: independent fresh-context subagent running DeepSeek V4.1 Flash
(`opencode-go`), no access to the author's conversation or confidence. The
separate `omp` endpoint was unavailable, so both review seats are independent
same-family cold subagents, transparently disclosed. The orchestrator saved
this seat report after the reviewer returned.

## ROUND 1

### Result
No FATAL/MAJOR objection found.

### Independently verified
- **Statement and kernel check.** `Bounty.target` is literally
  `¬ (type_of% @Erdos859.erdos_859)`, i.e. the exact negation of the pinned
  upstream declaration, not a weakened restatement. Re-ran
  `tools/check_lean.sh` with `--upstream-import
  'FormalConjectures.ErdosProblems.«859»'` and a scratch JSON; exited 0 with
  `verdict: accepted`, `reason: ok`, zero error lines, axioms exactly
  `[propext, Classical.choice, Quot.sound]`. The scratch report is byte-identical
  to `verify/lean_report.json`.
- **Static hygiene and proof structure.** Independent comment/string-stripped
  scanning found no `sorry`, `admit`, `axiom`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `opaque`, or debug options.
  `counterexample_of_estimates` correctly identifies the canonical density via
  limit uniqueness and applies the proven limits
  `divisorDensity_log_rate_liminf` and
  `divisorDensity_critical_scaled_tendsto_zero`; no use of the upstream `sorry`.
- **Statement fidelity and digest.** `divisorDensity`,
  `divisorSumSet_hasDensity`, `divisorDensity_pos`, `delta`, the analytic
  obstruction, and both asymptotic endpoints match the informal theorem and the
  paper's Theorem 1.1. No apparent loophole in the formalization; the negation
  proof cannot have a positive-statement bridge, and `RESEARCH.md` correctly
  justifies omitting `lean_upstream_decl`.
- **Provenance hashes.** Verified exact SHA-256/size matches for
  `Erdos859Disproof.lean` (1,724,117 bytes, `f13c…`), `UPSTREAM_859.lean`
  (2,669 bytes, `b574…`, equal to pinned FC `859.lean` at `9097e2f9`),
  `proofs/Erdos859Counterexample.lean` (1,791,327 bytes, `bebc…`),
  `accepted/erdos859.lean` (1,721,167 bytes, `c801…`), and
  `papers/erdos859-divisor-sums.pdf` (244,745 bytes, `b32a…`, 27 pp., dated
  18 Sep 2026). Diff against the downloaded source confirms only the declared
  non-proof adaptations (import removal, `fcTypeOfName%` → `type_of% @…`, 976
  diagnostic lines removed, attribution header added).
- **Sanity computation.** Re-running `experiments/sanity859.py` from a scratch
  copy reproduced `experiments/results.json` byte-for-byte (`21a7…`), runtime
  ≈1.4 s. Exact densities, bounds, `delta = 0.08607133205593431`, `lambda* =
  1.4426950408889634`, and both controls pass. Independent brute-force residue
  enumeration reproduced `d_1` through `d_12`.
- **Attribution and priority.** Paper text confirms Kruer/Kohlmeyer authorship,
  18 Sep 2026 date, Theorem 1.1, Corollary 1.2, and the OpenAI Codex
  acknowledgment. Conjectures.io dates (verified 18 Sep, approved 21 Sep,
  certified 23 Sep), JENW1N publication (repo/commit 10 Oct 2026), Hexagon
  21 Nov 2026 edition, EPD `OPEN` status with the two `PARTIAL` submissions
  `49ycpt`/`23hzeg`, `erdosproblems.ai` 29 Nov 2026 review, Left-to-Solve PR
  `#398102` (29 Dec 2026) with file-header credit, and issue `#424301`
  (31 Dec 2026) all check out. No priority claim is made by this bundle.
- **Gate hygiene.** `LITERATURE.md` contains a plain
  `GATE1_DECISION: PROCEED` and no `TODO`; `SUBMISSION.md` has no forbidden
  markers; `manifest.json` has accurate `claim: solved`,
  `verification_mode: lean`, theorem, negated declaration, and a 385-character
  disclosure.

### Minor non-blocking notes (Round 1)
1. `LITERATURE.md` listed `verification/erdos859.json` and `erdos859.log`
   under commit `8b9db1d8`, but they were added in later archive commit
   `a624e9de`. The JSON records `source_commit` `8b9db1d8` (not FC commit
   `8432eac9`); the older FC commit is not publicly retrievable, so the
   header-only comparison rests on the frozen reference copy.
2. `sanity859.py` negative "mutated rule" control was a hardcoded
   `Fraction(0,1)` rather than an actual mutated computation; methods A/C share
   the `representable` predicate. The verified values were independently
   confirmed.
3. `RESEARCH.md`'s phrase "finite data of the Kruer–Kohlmeyer paper" was loose,
   as the paper gives the periodicity formula but no explicit `d_t` table.

> (Round 1) OPEN_OBJECTIONS: 0
> (Round 1) VERDICT: PASS

## Author resolution of Round-1 minor notes
- Fixed provenance note: LITERATURE now places the verification files at
  archive commit `a624e9de`, distinguishes `source_commit 8b9db1d8` from the
  frozen-reference FC commit `8432eac9`, and notes the frozen copy.
- Fixed sanity negative control: script now actually recomputes a mutated
  residue rule omitting divisor 1 for `t=1` and asserts its density 0 conflicts
  with the exact density 1; `results.json` regenerated identically.
- Fixed RESEARCH wording: paper gives the density method/periodicity formula,
  not an explicit `d_t` table; finite tables are in EPD partial submissions.
- Also fixed related minor notes from Seat B (see seat-B file): Conjectures.io
  verification/approval/certification dates; status-field wording for
  erdosproblems.com; Hexagon AI-generated/human-unchecked label; Left-to-Solve
  merged-file line count 8,849 (site shows 8,848).

A fresh Round-2 final re-audit is being requested on the updated artifacts.

## ROUND 2 (fresh final re-audit)

No FATAL/MAJOR objections found.

- **All Round-1 fixes verified.** `LITERATURE.md` assigns
  `verification/erdos859.json`/`.log` to archive commit `a624e9de` (parent
  `8b9db1d8`), distinguishes JSON `source_commit` `8b9db1d8` and Lean 4.33.1
  from frozen-reference FC commit `8432eac9`, and relates `8432eac9` to
  `references/PROVENANCE.json`/the frozen copy. Left-to-Solve PR `#398102` is
  recorded as 8,849 merged lines (GitHub API additions = 8,849) versus 8,848
  shown on the site.
- **Sanity checks verified.** Scratch rerun of `sanity859.py` succeeded,
  reproduced `experiments/results.json` byte-for-byte (`21a7b519…a39ca3`), and
  passed all method-agreement, bound, expected-value, positive-control, and
  negative-control checks. The mutated `t=1` residue rule omitting divisor 1 is
  genuinely computed and yields density `0`, conflicting with exact density `1`.
- **Statement and kernel verified.** `Bounty.target` remains exactly
  `¬ (type_of% @Erdos859.erdos_859)`. The scratch kernel run exited 0 with
  `verdict: accepted`, `reason: ok`, zero error lines, axioms exactly
  `[propext, Classical.choice, Quot.sound]`, and is byte-identical to
  `verify/lean_report.json` (`31b8c119…5ac9bf`). Comment/string-stripped source
  scan found no `sorry`, `admit`, `unsafe`, custom `axiom`, forbidden commands,
  or unsafe options.
- **Hashes and upstream fidelity verified.** `Erdos859Disproof.lean` is
  1,724,117 bytes with SHA-256 `f13c52c3…2e8649e`; `UPSTREAM_859.lean` is 2,669
  bytes with SHA-256 `b5740250…da8698` and is byte-identical to the pinned
  local FC file at commit `9097e2f9`.
- **Wording and gate hygiene verified.** `RESEARCH.md` states the paper gives
  no explicit `d_t` table and attributes finite tables to EPD partial
  submissions; Conjectures.io verification/approval/certification dates are
  separated; community-database open status is distinguished from
  erdosproblems.com having no status field; Hexagon is labeled
  AI-generated/human-unchecked. `SUBMISSION.md` is 7,828 characters with no
  forbidden markers, `manifest.json` disclosure is 385 characters, no priority
  is claimed, and the digest remains honestly scoped to verification of prior
  work.

OPEN_OBJECTIONS: 0
VERDICT: PASS
