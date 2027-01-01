# Blind Adversarial Review — Erdős #12 (second fresh-context subagent, DeepSeek V4.1 Flash)

Reviewer seat: a second independent fresh-context subagent running DeepSeek V4.1 Flash (`opencode-go`), with no access to the author's conversation or confidence. The separate `omp` endpoint returned HTTP 429 insufficient balance, so both review files are independent same-family cold subagent reviews, transparently disclosed rather than presented as a different model family. Scope was restricted to the problem-directory artifacts listed in the review prompt.

## Referee Audit — Erdős Problem #12

**Scope reviewed:** `SUBMISSION.md`, `LITERATURE.md`, `RESEARCH.md`, `manifest.json`, `lean/Erdos12Solved.lean`, `lean/UPSTREAM_12.lean`, `verify/lean_report.json`, `experiments/sanity12.py`, `experiments/results.json`, and `tools/check_lean.sh`. Scratch work was kept under `/tmp/opencode/e12/`; repository files were not modified.

### 1. Statement fidelity and upstream history

- `lean/UPSTREAM_12.lean` is byte-identical to `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/12.lean` and to the git blob at pinned commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; SHA-256 is `e17467df4195e082231c0e1e89bfcf7bc7744d2708e7c3afcec6cd4902c3b579`.
- `lean/Erdos12Solved.lean` is exactly the attributed `JENW1N/erdos12-proof` file `Erdos12AllParts.lean` (SHA-256 `5e39f16891198564ecf64624f2be03d0a4eec942f72dda3018dc153471e2b0fb`) with only the appended wrapper block.
- The wrapper's `Erdos12.IsGood` is character-for-character the upstream definition. Its three wrapper declarations reproduce the quantifiers, `Icc`, `ncard`, `sqrt`, `(1 - c)`, strict `<`, and subtype `Summable` exactly.
- I independently compiled an appended fidelity check defining fresh expected propositions and requiring `@Erdos12.erdos_12.parts.i`, `_ii`, `_iii`, and `_all` to inhabit them. Lean exited 0 and printed the expected conjunction type. Thus `Erdos12.erdos_12_all` closes the full pinned statement (i)–(iii), with no loophole found. The zero-convention discussion in `LITERATURE.md` is correct: `0 ∣ m` only for `m = 0`, `Icc 1 N` excludes zero, and Lean's `1 / 0 = 0`.
- The old `answer(...)` history is relevant to provenance but not a loophole. Commits `a20bf696` and `03c28756` marked parts (i)/(ii) solved with `answer(True) ↔ ...` and `answer(False) ↔ ...`; commit `7db2ea3b` removed prop-valued `answer(...)` shapes. The old elaborator's `.alwaysTrue` behavior gave `True ↔ P` and `False ↔ ∃...`, equivalent to `P` and `¬∃...`. The released AlphaProof Nexus files retain those `True`/`False` targets; the wrappers convert them correctly with `.mp True.intro` and `.mpr`.

### 2. Mathematical correctness and dependency audit

- **Congruence-separation lemma:** Correct. For a block element `a ∈ B_i`, any larger `b, c` lie in blocks `≥ i`. If one lies in a later block, `b + c ≡ 1` or `2 (mod q_i)`, contradicting `q_i ∣ a` and `q_i > 2`. For all three in the same block, `2a < b + c ≤ 2U_i < 3L_i ≤ 3a` excludes a multiple of `a` strictly between `2a` and `3a`. The digest's phrase “would force `b+c=2a`” is slightly imprecise, but the conclusion is valid.
- **Part (i):** Prime recursion via Bertrand, CRT residues, and scale separation are sound. The estimates `q_{j+1}⁴ / P_j³ → 0` and `T_jP_j / M_j → 0` justify the eventual `[M_j, (7/5)M_j]` containment. `T_j = ½√M_{j+1} + O(1)` supports the uniform `1/3` lower bound for all large `N`; the upper bound `≤ 2` used to keep `liminf` finite is also valid.
- **Part (ii):** The blocks satisfy `2·14M_j < 3·10M_j` (`28 < 30`) and are strictly ordered. The class count `≥ 4M_j/Q_j - 1` and exponent comparison with leading term `(ac-1)j² > 0` are correct. The negation quantifiers in `Erdos12.erdos_12.parts.ii` and the conjunction are correct. The actual Lean proof handles any universal `c > 0` by replacing it with `c' = min(c, 1/2)`; the human digest omits that reduction explicitly, but the formal proof and paper include it. `parameterwise_dense` correctly retains `∀c ∃A ∃N₀` rather than exchanging quantifiers.
- **Part (iii):** The proof dependency is genuinely internal, not imported or admitted. The chain runs through `Erdos12AllParts.part_iii` → `Erdos12Proof.erdos_12_iii` → `Erdos12Proof.prefix_score_bound` → `expectedPrefixScore_uniform` and the embedded analytic modules. The finite-to-primitive reduction, `2`-adic reduction, restriction/sieve estimates, prefix-weight bound, and finite-to-infinite summation bridge are all present in the file. Constants introduced by `Classical.choose` select proved existentials; no circular or unproved assumption appears. The stale comment in `Summability.lean` saying `UniformBoundTarget` is “awaiting the analytic proof” does not reflect the final `Main.lean`, which proves it.

### 3. Mechanical verification

- I reran the supplied command:
  `FC_DIR_OVERRIDE=/root/lts-lean/erdos12-proof tools/check_lean.sh --file problems/erdos-12/lean/Erdos12Solved.lean --theorem Erdos12.erdos_12_all --json /tmp/opencode/e12/reviewer_check2.json --timeout 800`
  It returned `verdict: accepted`, `reason: ok`, axioms exactly `[propext, Classical.choice, Quot.sound]`, zero error lines. The JSON is byte-identical to `problems/erdos-12/verify/lean_report.json`.
- An independent appended Lean check also verified `#print axioms` for each of the three wrapper theorems, `Erdos12.erdos_12_all`, and `Erdos12AllParts.uniform_reciprocal_bound`; all reported only `[propext, Classical.choice, Quot.sound]`.
- The proof file imports only `Mathlib`. A proper nested-comment-aware scan found no code occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `set_option`, `run_cmd`, `#eval`, `#check`, `#print`, or custom macro/initialization commands.
- Environment checks match the claim: Lean `4.35.0-rc2`, Mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The two “ring tactic failed” lines in `log_tail` are non-error tactic suggestions; exit status was 0.

### 4. Prior art, citations, and honesty

- The primary citations check out: Tsoukalas–Kovsharov–Shirobokov et al., *Science* **394**, 234–239 (2026), DOI `10.1126/science.aej2213`, arXiv `2605.22763v2`; AlphaProof Nexus repository commit `0647711a71183c1ea492ad60860776617ce1ea88` with matching file hashes.
- Howe–Huffman–Kohlmeyer–Kruer manuscript dated 5 November 2026; Hexagon `2611.00765v1` dated 21 November 2026; repository commit `91e9d493ed79404a5e329a614fd29888d79dbfce` with matching `Erdos12AllParts.lean` hash.
- FC PR #8654 is open and was created 29 November 2026; the pinned upstream file still marks part (iii) open. EPD currently still shows the problem open.
- Attribution is explicit and repeated. The bundle expressly claims **no new mathematical priority**; its contribution is assembly, exact-statement wrappers, independent kernel/axiom audit, and sanity checks. The claim `solved` is defensible as resolution of the tracked formal statement, not as new mathematics.

### 5. Sanity experiment

- Running a copy of `sanity12.py` under `/tmp/opencode/e12/` reproduced the stored `experiments/results.json` byte-for-byte.
- Positive control passes; the negative control (`12 ∣ 24 + 36`) is correctly rejected. Part-(i) rows have exact `K`, `P`, `M`, `T`, CRT residues, and all satisfy `max(B_j) < (7/5)M_j`. Part-(ii) rows have exact counts and meet the lower-bound inequality; they also pass the stronger `count ≥ ceil(√(14M_{j+1}))` check.
- Minor harness weakness: `main()` does not assert the part-(i) ratio field or part-(ii) `meets_bound` field before writing the `"sanity-checked"` verdict, and the stored part-(ii) comparison uses `isqrt` rather than the exact real/ceil threshold. The actual values still pass.

### Objections

**OBJ-1 [MINOR] — Wrapper declaration names and unperformed upstream type check.**
The wrapper redefines `Erdos12.IsGood` and names its theorems `erdos_12_parts_i`, `erdos_12_parts_ii`, `erdos_12_parts_iii` rather than defining the literal upstream names `erdos_12.parts.i`, etc. `manifest.json` leaves `lean_upstream_import` and `lean_upstream_decl` empty, so the stored `lean_report.json` does not itself include a mechanical comparison against the upstream declarations. I independently verified the types are identical and the statements are closed, so this is a documentation/process precision issue, not a fidelity failure.

**OBJ-2 [MINOR] — Citation chronology wording.**
`SUBMISSION.md` and `LITERATURE.md` say Conjectures.io “certified” the part-(iii) proof on 6 November 2026 and approved it on 10 November 2026; the public record distinguishes kernel verification on 6 November, approval on 10 November, and certification/public record on 11 November. Also, FC PR #8654 was opened 29 November 2026, after the pinned commit of 24 November 2026, so “open at the pinned commit” is chronologically imprecise. Separately, `LITERATURE.md` says the pinned file leaves part (iii) as `sorry` “although parts i and ii are marked research solved”; in fact all three declarations still have `sorry` proof placeholders at that commit, with parts i/ii carrying solved-category metadata and external `formal_proof` links.

**OBJ-3 [MINOR] — Minor imprecision in the human proof digest.**
The digest says the primitive reduction assigns “at most two per minimal element”; the actual injective assignment gives at most one non-minimal element per minimal core element (or at most two elements total including the core element itself). The digest also omits the explicit `c' = min(c, 1/2)` reduction for universal `c ≥ 1` in part (ii), and the congruence-separation proof phrase “would force `b+c=2a`” is imprecise because `2a < b+c < 3a` actually admits no multiple of `a`. The formal Lean proof handles all of these correctly.

**OBJ-4 [MINOR] — Stale internal comment.**
`Erdos12Solved.lean` retains a comment in the embedded `Erdos12/Summability.lean` block saying `UniformBoundTarget` is “awaiting the analytic proof,” even though the later `Erdos12/Main.lean` block proves the needed prefix bound and closes `erdos_12_iii`. This could confuse a reader but introduces no assumption or circularity.

**OBJ-5 [MINOR] — Weak assertions in the sanity harness.**
`experiments/sanity12.py` asserts only the separation controls and part-(i) residue checks; it does not assert the part-(i) upper-ratio check or the part-(ii) `meets_bound` checks, yet always records `"verdict": "sanity-checked"`. The part-(ii) comparison also compares to `floor(√(14M_{j+1}))` rather than the exact real threshold. The recorded values pass both the stored check and an independent ceil-threshold check.

### Author resolution of the minor objections (after the referee run)
- OBJ-1 fixed: wrapper declarations now use the exact upstream names `Erdos12.erdos_12.parts.i`, `.parts.ii`, `.parts.iii`; the conjunction remains `Erdos12.erdos_12_all`. File recompiled and kernel-accepted.
- OBJ-2 fixed: chronology corrected to verification 6 Nov, approval 10 Nov, certification 11 Nov; PR #8654 described as opened 29 Nov after the pinned 24 Nov commit and still open on 2027-01-01; LITERATURE now states all three pinned declarations still carry `sorry`, with i/ii carrying solved metadata/external links and iii open metadata.
- OBJ-3 fixed: injective primitive assignment and `c' = min(c,1/2)` reduction added to SUBMISSION/RESEARCH; congruence-separation sentence now states $(2a,3a)$ contains no multiple of $a$.
- OBJ-4 fixed: stale embedded comment changed to note that `UniformBoundTarget` is proved later in the same file by the prefix-score closure.
- OBJ-5 fixed: `sanity12.py` now records and asserts the exact squared inequality for every part-(ii) row and asserts the part-(i) ratio field; `results.json` regenerated.

No unresolved FATAL or MAJOR objection remains.

OPEN_OBJECTIONS: 0
VERDICT: PASS
