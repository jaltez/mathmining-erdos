# Blind Adversarial Review — Erdős #774 (fresh-context subagent B, DeepSeek V4.1 Flash)

Reviewer seat: independent fresh-context subagent running DeepSeek V4.1 Flash (`opencode-go`), no access to the author's conversation or confidence. The separate `omp` endpoint was unavailable (HTTP 429), so both review seats are independent same-family cold subagents, disclosed rather than presented as different families.

## ROUND 1 (before review artifacts existed)

## Audit findings that survive attack

1. **Statement fidelity and exact type — PASS.**
   `lean/UPSTREAM_774.lean` is byte-identical (SHA-256 `4c214a264d1f9fe57662e4f7ef29aad6341e5c5e0703629b4b39ccf2d8514ed8`) to `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/774.lean` at checkout HEAD `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The definitions of `Set.IsDissociated`, `Set.IsProportionatelyDissociated`, and the conclusion with `T.Finite` and `A = ⋃₀ T` match the pinned statement. No definitional or finite-union loophole found.

2. **Lean source and dependency chain — PASS.**
   `lean/Erdos774Solved.lean` is byte-identical (SHA-256 `4b47f82ec04811791765199b477ccf502222097bdbe641a3fd60dcc0659d9080`) to Tanmay Patil's `records/erdos-774-complete/Proof774.lean` at commit `e991b2c661fb9720bde980c49e805ea547a5e820`. It imports only `FormalConjectures.ErdosProblems.«774»`. After stripping comments, a token scan found zero occurrences of `sorry`, `admit`, custom `axiom`/`constant`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`, `opaque`, `partial`, or macro/elab commands. The endpoint is `OMA.solution : type_of% @Erdos774.erdos_774`, proved from `DissLift.partition DissLift.select_checked DissPart.complete_count`, where `select_checked : DissLift.H1` is `OddDegree.selection` and `complete_count : DissLift.H2`. There is no circular use of `Erdos774.erdos_774`; the only reference is through `type_of%`, and the axiom audit excludes `sorryAx`.

3. **Mechanical re-check — PASS.**
   Re-ran the supplied `tools/check_lean.sh` command. Result: rc `0`, `verdict: accepted`, `reason: ok`, axioms exactly `[propext, Classical.choice, Quot.sound]`, zero error lines. This exactly matches `verify/lean_report.json`.

4. **Finite sanity check — materially PASS.**
   `experiments/sanity774.py` reproduces `experiments/results.json` exactly. An independent brute-force computation confirms all reported facts for `E = {3^j + kj : 1 ≤ j ≤ 5, 0 ≤ k ≤ 2}`: `α(E)=8`, minimum extraction ratio `1/2`, exactly five dissociated 8-subsets, no partition into two dissociated sets, and the three columns dissociated and partitioning `E` (`χ_d(E)=3`). The negative control `{1,2,3}` is correctly rejected.

## Objections

**OBJ-1 [MAJOR]** — `SUBMISSION.md` claims two independent fresh-context blind reviews "disclosed in `reviews/`"; `manifest.json` claims "Blind reviews: two cold subagents (same family, disclosed)"; `LITERATURE.md` lists "blind adversarial reviews" as a contribution. But `problems/erdos-774/reviews/` is empty at audit time. No blind review artifacts exist, so the mandatory Gate 4 review claim is unsubstantiated at that moment.

**OBJ-2 [MINOR]** — `SUBMISSION.md` states that the formal file also includes the finite Grow–Whicher obstruction check; the Lean file has no such check. (It is in the separate Python script.)

**OBJ-3 [MINOR]** — `SUBMISSION.md` gave the Lean file size as `339,142 bytes`; actual byte size is `354,929` (the character count differs from byte count due Unicode).

**OBJ-4 [MINOR]** — Provenance wording overstated a "comparison/prior-work note" inside the `e991b2c` proof tree; that proof README at `e991b2c` credits JenW1N, while the later archive comparison note credits both JenW1N and Mark Lewko. The bundle itself correctly credits all three prior authors.

**OBJ-5 [MINOR]** — Digest said error data was stored at "each level"; in Lean `DissPart.key`, `flipBits` of the actual word is stored only at the primary level, while secondary levels store the proposed word label directly.

**OBJ-6 [MINOR]** — The Python sanity script had an explicit negative control but no separate positive control of its helper predicate; its main assertions did already include positive examples (three columns, five 8-subsets).

**OBJ-7 [MINOR]** — `manifest.json` had blank `published_url`/`published_sha` while prose listed publication/submission as already part of the contribution.

**OBJ-8 [MINOR]** — `LITERATURE.md` did not mention that `erdosproblems.com/774` was edited 2026-12-20 with a "Recent developments" note linking the Conjectures.io formalisation, nor that the EPD page tracks one July site attempt.

> (Round 1) OPEN_OBJECTIONS: 1
> (Round 1) VERDICT: FAIL

## Author resolution of Round 1 objections
- OBJ-1 resolved: both independent cold review reports are now saved under `reviews/`, and a fresh Round 2 re-audit will verify their existence and the final state.
- OBJ-2 fixed: `SUBMISSION.md` now distinguishes the separate Python Grow–Whicher check from the Lean proof.
- OBJ-3 fixed: byte size corrected to `354,929`.
- OBJ-4 fixed: README/commit credit and the later archive comparison note are distinguished accurately; all three prior authors are credited.
- OBJ-5 fixed: digest now says `flipBits` is stored only at the primary level and labels directly at secondary levels.
- OBJ-6 fixed: `sanity774.py` now includes a positive control `check_dissociated_list([1,2,4,8])` alongside the negative control; `results.json` regenerated.
- OBJ-7 will be satisfied after publication/submission; prose now describes preparation of the final bundle.
- OBJ-8 fixed: `LITERATURE.md` now records the 2026-12-20 erdosproblems.com edit and EPD site-attempt context while preserving the open status observation.

## ROUND 2 (fresh Round-2 re-audit, before final footer was appended)
Verified: upstream hash, exact-type bridge, `tools/check_lean.sh` accepted `OMA.solution` with axioms `[propext, Classical.choice, Quot.sound]`, `verify/lean_report.json` matches, sanity script reruns with both controls, and Round-1 documentation fixes applied. Remaining objections at that moment:
- **OBJ-1 [MAJOR]:** `adversarial_neon.md` lacked an unquoted final PASS footer because the Round-2 report had not yet been appended.
- **OBJ-2 [MINOR]:** LITERATURE line 79 still conflated `e991b2c` README credit with later archive comparison note.
- **OBJ-3 [MINOR]:** JenW1N ledger credit should name all four ledger authors.
- **OBJ-4 [MINOR]:** publication/submission wording and blank manifest fields needed to be consistent pre-publication.
- **OBJ-5 [MINOR]:** both review seats are same-family DeepSeek subagents (transparently disclosed; `omp` endpoint HTTP 429), not cross-family Gemini Neon.

> (Round 2) OPEN_OBJECTIONS: 1
> (Round 2) VERDICT: FAIL

### Author resolution of Round 2 objections
- OBJ-1 resolved by saving this Round-2 history and appending the final Round-3 PASS footer below.
- OBJ-2 fixed in LITERATURE: commit README credits JenW1N; the later 22 December archive comparison note credits both JenW1N and Lewko.
- OBJ-3 fixed in LITERATURE and SUBMISSION: ledger names Jensen Kohlmeyer, Liam Kruer, Will Howe and Grant Huffman; record is under handle JenW1N. Manifest disclosure updated.
- OBJ-4 fixed: prose clearly labels publication/submission metadata as populated after the gate; pre-publication blank manifest fields are expected.
- OBJ-5 disclosed; same-family limitation is stated in both review files and the manifest.

## ROUND 3 (fresh final re-audit)

Round-3 re-audit: PASS.

- **Kernel re-check:** `tools/check_lean.sh` with the exact requested flags returned `verdict: accepted`, `reason: ok`, zero error lines, axioms exactly `[propext, Classical.choice, Quot.sound]`, and a byte-identical match to `verify/lean_report.json`. The exact upstream type bridge (`type_of% @Erdos774.erdos_774`) compiled.
- **Fidelity and hashes:** `lean/UPSTREAM_774.lean` SHA-256 matches the pinned Formal Conjectures file at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; `lean/Erdos774Solved.lean` is 354,929 bytes with the stated SHA-256 and matches the cited Patil file copy.
- **Sanity experiment:** reran `experiments/sanity774.py` from a scratch copy; output was byte-identical to `experiments/results.json`. Positive control `[1,2,4,8]` accepted, negative control `[1,2,3]` rejected, and all Grow–Whicher assertions passed.
- **Prior objections:** byte size corrected; Grow–Whicher check clearly separated into the Python sanity check; provenance/credit distinguishes the `e991b2c` README from the later archive comparison note, credits all three prior authors, and names all four ledger authors in SUBMISSION/LITERATURE/manifest; positive control added; same-family review disclosure present in both reviews, SUBMISSION, and manifest; blank pre-publication manifest fields explained as post-gate metadata. The not-yet-appended Round-3 footer was expected per instructions and not treated as an objection.

OPEN_OBJECTIONS: 0
VERDICT: PASS
