# Blind Adversarial Review — Erdős #774 (fresh-context subagent A, DeepSeek V4.1 Flash)

Reviewer seat: independent fresh-context subagent running DeepSeek V4.1 Flash (`opencode-go`), no access to the author's conversation or confidence. The separate `omp` endpoint was unavailable (HTTP 429), so both review seats are independent same-family cold subagents, disclosed rather than presented as different families.

## ROUND 1

## Referee audit — Erdős Problem #774

### 1. Statement fidelity — PASS
- `lean/UPSTREAM_774.lean` is byte-identical to the pinned FC file at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`HEAD` verified): SHA-256 `4c214a264d1f9fe57662e4f7ef29aad6341e5c5e0703629b4b39ccf2d8514ed8`.
- The compiled upstream module was inspected with `#print`; its definitions of `Set.IsDissociated` and `Set.IsProportionatelyDissociated` and the type of `Erdos774.erdos_774` match the pinned source exactly. The source hash in the Lake trace and Lean 4.33.1 build trace are consistent.
- `OMA.solution` has the exact upstream type. The exact-type bridge `example : (type_of% @Erdos774.erdos_774) := @OMA.solution` elaborated successfully.
- No definitional loophole: `IsDissociated` uses strict injectivity over all finite subsets (so `{0}` is not dissociated); `IsProportionatelyDissociated` requires a single real `c > 0`; `T.Finite` is the intended finite union. The proof actually establishes the stronger statement without `A.Infinite`, which is harmless.

### 2. Proof correctness, digest, and static hygiene — PASS
- The Lean file imports only `FormalConjectures.ErdosProblems.«774»`, contains no custom axioms, `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`/`constant`, macros/elaborators, or `set_option` hacks. The only attributes are 56 `@[simp]` attributes.
- Top-level architecture is genuine and non-circular: `DissLift.H2` and `DissPart.complete_count`; `DissLift.H1` and `OddDegree.selection`; `DissLift.partition` combines them via `pass_to_sets` / `Finset.rado_selection`; `OMA.solution` applies `partition` to `DissLift.select_checked` and `DissPart.complete_count`.
- The human digest matches the formal structure: cancellation to disjoint equal-sum sides, dominant primary level, fixed-profile counting/recovery, finite selection, and Rado selection. The uniform palette `Fin b × (Fin b → Bool)` depends only on `δ`, since `b = s(δ)^4`.
- The upstream theorem itself has `sorry`, but the proof never uses that theorem as a value; `#print axioms OMA.solution` contains no `sorryAx`.
- Hash check: `Erdos774Solved.lean` SHA-256 is `4b47f82ec04811791765199b477ccf502222097bdbe641a3fd60dcc0659d9080`, byte-identical to the cited Patil `Proof774.lean` at commit `e991b2c...`.

### 3. Mechanical verification — PASS
Re-ran the supplied `tools/check_lean.sh` command against `/root/lts-lean/formal-conjectures` (Lean 4.33.1): verdict `accepted`, reason `ok`, zero error lines, axioms exactly `[propext, Classical.choice, Quot.sound]`; output JSON byte-identical to `verify/lean_report.json`. Independent static scans confirmed no forbidden proof escapes.

### 4. Prior art / honesty — substantively PASS, with minor documentation defects
- `claim: "solved"` is defensible: the exact pinned formal theorem is kernel-proved, no priority is claimed, and the three prior proofs/formalizations (Lewko, JenW1N, Patil/Codex) are explicitly credited in the bundle.
- Verified citations: Lewko commit `da9acc7e...` exists dated 13 Dec 2026 and `Solution.lean` contains `Sidon.partition`; Conjectures.io record `697cba67-...` exists for problem 774, verified 12 Dec and approved 15 Dec 2026; Patil commit `e991b2c...` exists dated 20 Dec 2026 and file hash matches.
- Minor documentation inaccuracies were raised as objections below.

### 5. Finite sanity experiment — PASS, with minor control caveat
Copied `sanity774.py` to `/tmp/opencode/e12`, reran it, and obtained byte-identical `experiments/results.json`. Independent brute-force recomputation confirmed `α(E)=8`, minimum extraction ratio `1/2`, exactly five dissociated 8-subsets, no two-coloring, three columns dissociated/partitioning (`χ_d(E)=3`), and the negative control rejected. No dedicated explicit positive control was run through the helper predicate at Round 1.

### Objections (Round 1)
- **OBJ-1 MINOR:** byte size stated as 339,142 instead of 354,929.
- **OBJ-2 MINOR:** prose said the Lean file included the finite Grow–Whicher check; it is in the Python script.
- **OBJ-3 MINOR:** Patil's proof README at commit `e991b2c` credits JenW1N but not Lewko; the later archive comparison note credits both.
- **OBJ-4 MINOR:** JenW1N author attribution should avoid under-crediting and state handle-vs-summary provenance carefully.
- **OBJ-5 MINOR:** reviews directory was empty at audit time; ensure review files exist before publication/submission.
- **OBJ-6 MINOR:** `sanity774.py` had no explicit positive control through `check_dissociated_list`.

All six objections are documentation/ancillary issues; none affects the exact statement, kernel check, axiom audit, theorem proof, or substantive attribution.

OPEN_OBJECTIONS: 0
VERDICT: PASS

## Author resolution
- OBJ-1 fixed: byte size corrected to 354,929.
- OBJ-2 fixed: prose now distinguishes the Python Grow–Whicher check from the Lean proof.
- OBJ-3 fixed: commit README credit and later archive comparison note are distinguished accurately.
- OBJ-4 fixed: credit now says record under handle JenW1N with secondary-summary author caveat.
- OBJ-5 resolved: both review artifacts now exist; fresh Round 2 will confirm.
- OBJ-6 fixed: explicit positive control `[1,2,4,8]` added through `check_dissociated_list`.

## ROUND 3 (fresh final re-audit)

The fresh Round-3 audit confirmed:
- `tools/check_lean.sh` accepted `OMA.solution` with exact upstream type and axioms `[propext, Classical.choice, Quot.sound]`, zero error lines, matching `verify/lean_report.json`.
- Upstream and proof hashes/sizes match; sanity script reruns with positive and negative controls; all Round-1/Round-2 documentation and credit objections are resolved.

OPEN_OBJECTIONS: 0
VERDICT: PASS
