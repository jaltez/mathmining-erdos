# Blind Adversarial Review — Erdős #859 (Seat B, file seat)

Reviewer seat: independent fresh-context subagent running DeepSeek V4.1 Flash
(`opencode-go`), no access to the author's conversation or confidence. The
separate `omp` endpoint was unavailable, so both review seats are independent
same-family cold subagents, transparently disclosed. The orchestrator saved
this seat report after the reviewer returned.

## ROUND 1

### Result
No FATAL/MAJOR objection found.

### 1. Statement fidelity and Lean verification
- `lean/UPSTREAM_859.lean` is byte-identical to the pinned local
  `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/859.lean`
  (SHA-256 `b5740250…da8698`, 2,669 bytes) at commit `9097e2f9…`.
- Independent scratch Lean check (`--upstream-import
  'FormalConjectures.ErdosProblems.«859»'`, timeout 880) returned `EXIT:0`,
  `verdict: accepted`, `reason: ok`, axioms exactly
  `[propext, Classical.choice, Quot.sound]`, zero error lines. Output JSON is
  byte-identical to `verify/lean_report.json`. The source already imports the
  module, so the `--upstream-import` flag is idempotent; `RESEARCH.md`'s logged
  command differs only in omitting that flag. No positive
  `--upstream-decl` bridge is needed because the target is a negation, and that
  omission is explicitly justified.
- Additionally checked with Lean that `type_of% @Erdos859.erdos_859` is
  definitionally equal (`rfl`) to an explicit restatement of the pinned theorem,
  and that `¬ (type_of% @Erdos859.erdos_859)` prints exactly as the negation of
  that proposition. `#print axioms Erdos859.erdos_859` includes `sorryAx`,
  whereas `Bounty.target` does not: the upstream placeholder is not used.
- Static scan of comment-stripped source found no `sorry`, `admit`,
  `native_decide`, `implemented_by`, `extern`, custom `axiom`, `unsafe`,
  `opaque`, `set_option`, macros, elaborators, or debug commands. Only a benign
  `attribute [local instance] Classical.propDecidable` appears. No namespace
  `Erdos859` shadowing or statement redefinition.
- Mathematical logic (`counterexample_of_estimates` →
  `not_equivalent_of_liminf_and_scaled_limit`, density uniqueness, both limit
  theorems) is sound. No loophole found. Digest matches the paper (Theorem 1.1,
  `delta`, `criticalTilt`, `ballotCost`, upper/lower construction).

### 2. Hashes, sizes, provenance
All claimed hashes/sizes match:
- `Erdos859Disproof.lean`: 36,254 lines, 1,724,117 bytes, `f13c52c3…2e8649e`.
- `UPSTREAM_859.lean`: `b5740250…da8698` (pinned local and public `9097e2f9`).
- `JENW1N/.../proofs/Erdos859Counterexample.lean`: 37,218 lines, 1,791,327
  bytes, `bebc763e…a112ee`.
- `accepted/erdos859.lean`: 36,197 lines, 1,721,167 bytes, `c8011826…ca97aea`
  (also matches `accepted/PROVENANCE.json` binding to record `e060355f…`).
- PDF `erdos859-divisor-sums.pdf`: 244,745 bytes, `b32a2b99…0dc127`; 27
  pages, dated 18 September 2026, authors/title correct, Codex assistance
  acknowledged.
- Adaptation diff against source contains exactly the four claimed
  non-mathematical changes: removed `import TaskSupport`, replaced
  `fcTypeOfName%` in two theorem statements plus one docstring mention, removed
  976 trailing lines (975 `#print axioms` + 1 `#check`), and added header
  comment. No proof change.
- Frozen `FormalConjectures/ErdosProblems/859.lean` in JENW1N hashes to
  `8a0bb5c5…21a5773`, matching `references/PROVENANCE.json` for commit
  `8432eac9`; its diff against pinned `9097e2f9` is exactly removal of
  `module`, `public import` → `import`, and `@[expose] public section`. The
  `erdos_859` statement text is identical.
- All manifest links resolve (Conjectures.io itself returned HTTP 522 during
  the audit, but the record ID is corroborated by `erdosproblems.ai`, JSP PR
  #4904, `accepted/PROVENANCE.json`, and the erdosproblems.com link; not a
  fabricated citation).

### 3. Finite sanity script
- Scratch rerun reproduced `experiments/results.json` byte-for-byte
  (`21a7b519…a39ca3`).
- Exact densities for `t≤30`, agreement of methods A/B (`t≤14`) and C (`t≤8`),
  bounds `1/t!≤d_t≤1`, and first values are correct; independent recomputation
  for `t=1..8` agreed exactly. `delta=0.0860713320559342…`, `lambda*=
  1.4426950408889634…` match high-precision recomputation. Positive controls
  pass.

### 4. Attribution / honesty
- Prior priority rests with Kruer and Kohlmeyer; Codex assistance disclosure
  is in the paper and quoted accurately. Conjectures.io
  verification/approval/certification dates, JENW1N repo public date
  (2026-10-10), EPD status/open partials (`49ycpt`, `23hzeg`, working report),
  erdosproblems.ai replay/graded review, Hexagon exposition, and derivative
  Left-to-Solve PR #398102 / issue #424301 are all substantiated by live
  pages/APIs. The bundle explicitly claims no new mathematical priority.

### 5. Gate hygiene
- `LITERATURE.md`: standalone unquoted `GATE1_DECISION: PROCEED` present; no
  `TODO`.
- `SUBMISSION.md`: within 200–19,500; none of the forbidden markers; accurate
  disclosure; no overstatement of mechanical verification.
- `manifest.json`: `problem=859`, `claim=solved` (appropriate for complete
  refutation), `verification_mode=lean`, theorem `Bounty.target`, disclosure
  385 chars ≤400; absence of `lean_upstream_decl` justified.
- `RESEARCH.md`/`SUBMISSION.md` accurately distinguish finite sanity checks
  from the kernel-verified asymptotic theorem.

### Minor nits (Round 1, non-blocking)
1. **Provenance commit nuance:** `LITERATURE.md` listed
   `verification/erdos859.json` and `erdos859.log` under repo commit
   `8b9db1d8`, but those two files were added in later commit `a624e9de`
   (2026-10-10T05:41:16Z). Their content is genuine; the JSON does not itself
   mention FC commit `8432eac9` (that comes from references/PROVENANCE.json and
   frozen reference file).
2. **Left-to-Solve line count off by one:** `LITERATURE.md` said 8,848 lines;
   merged file and GitHub API additions are 8,849 lines (Left to Solve page
   displays 8,848).
3. **Negative-control wording:** `sanity859.py` hardcoded `mutated_t1 =
   Fraction(0,1)` rather than actually computing a mutated rule.
4. **Small wording nuances:** `SUBMISSION.md` said proof was "accepted by
   Conjectures.io on 18 September 2026" while `LITERATURE.md` correctly
   separates Lean verification (18 Sep), review approval (21 Sep), and
   certification (23 Sep); the erdosproblems.com page no longer displays a
   status field (open status is in community database/EPD). Conjectures.io was
   HTTP 522 at audit time; authorship is well corroborated elsewhere.
5. **Hexagon context:** Hexagon labels its version AI-generated and
   human-unchecked; the bundle listed it as exposition without repeating that
   disclaimer (while not claiming human review).

> (Round 1) OPEN_OBJECTIONS: 0
> (Round 1) VERDICT: PASS

## Author resolution of Round-1 minor notes
- Fixed provenance note: LITERATURE now lists the verification files under
  archive commit `a624e9de`, distinguishes `source_commit 8b9db1d8` from the
  frozen-reference FC commit `8432eac9`, and attributes the FC commit to
  `references/PROVENANCE.json`.
- Fixed line count: LITERATURE now states 8,849 lines in the merged file
  (shown as 8,848 on the site page).
- Fixed sanity negative control: script now actually computes the density of
  the mutated residue rule omitting divisor 1 for `t=1`; regenerated results.
- Fixed wording: SUBMISSION separates Lean verification (18 Sep), review
  approval (21 Sep), and certification (23 Sep); community database open status
  and erdosproblems.com no-status-field are distinguished.
- Added Hexagon disclaimer in LITERATURE and noted the labeled status in the
  SUBMISSION link list.

A fresh Round-2 final re-audit is being requested on the updated artifacts.

## ROUND 2 (fresh final re-audit)

No FATAL/MAJOR objections remain; no new minor notes.

- **Round-1 minor fixes verified.** `LITERATURE.md` now attributes
  `verification/erdos859.json` and `erdos859.log` to archive commit `a624e9de`,
  records JSON `source_commit` `8b9db1d8` (confirmed live), and attributes FC
  commit `8432eac9` to `references/PROVENANCE.json`/frozen reference copy
  (confirmed live: hash `8a0bb5c5…21a5773`). Left-to-Solve merged file has
  8,849 lines (site shows 8,848), confirmed via GitHub API PR #398102.
  `sanity859.py` genuinely computes the mutated rule omitting divisor 1 for
  `t=1`; scratch rerun exited 0 and reproduced `results.json` byte-identical
  (`21a7b519…a39ca3`), with all methods, bounds, expected values and controls
  passing. `RESEARCH.md` notes the paper has no explicit `d_t` table;
  Conjectures.io verification/approval/certification dates are separated;
  community-database status vs erdosproblems.com's absent status field is
  clarified; Hexagon is labeled AI-generated/human-unchecked.
  `SUBMISSION.md` (7,829 characters, within 200–19,500, no forbidden markers)
  and `manifest.json` (disclosure 385 ≤ 400, `problem=859`, `claim=solved`,
  `verification_mode=lean`, theorem `Bounty.target`) are gate-clean;
  `LITERATURE.md` has standalone `GATE1_DECISION: PROCEED` and no `TODO`; no
  priority overclaim.
- **Independent mechanical checks.** `lean/Erdos859Disproof.lean`: 36,254
  lines, 1,724,117 bytes, SHA-256 `f13c52c3231ba66a015a80d94801a4bf9e4beee77191e842a30d4b3162e8649e`,
  matching. `lean/UPSTREAM_859.lean`: SHA-256
  `b5740250e9f4c57ebeed08646a67ba8fabe3f8d3b85449143e909b6b91da8698`, matching
  pinned local `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/859.lean`
  (repo HEAD `9097e2f9…`). Kernel re-check via `tools/check_lean.sh` with
  `--upstream-import 'FormalConjectures.ErdosProblems.«859»'`: `EXIT:0`,
  `verdict: accepted`, `reason: ok`, zero error lines, axioms exactly
  `[propext, Classical.choice, Quot.sound]`; output JSON byte-identical to
  `verify/lean_report.json` (SHA-256 `31b8c119…5ac9bf`). Statement is exactly
  `Bounty.target : ¬ (type_of% @Erdos859.erdos_859)` inside `namespace Bounty`;
  comment/string-stripped source audit finds no `sorry`, `admit`,
  `native_decide`, `implemented_by`, `extern`, custom `axiom`, `unsafe`,
  `opaque`, `set_option`, macros, `#print`/`#check`, and no namespace shadowing
  of `Erdos859` or redefinition of the target.

OPEN_OBJECTIONS: 0
VERDICT: PASS
