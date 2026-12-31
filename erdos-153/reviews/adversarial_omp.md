All evidence is in. Composing the Round 2 report.

---

# Adversarial Referee Report — Erdős Problem #153 — ROUND 2 (confirmation of fixes)

**Claim under audit:** PARTIAL — Lean 4 kernel-verified universal bound `liminf f ≥ 25` (+ explicit `|A| ≥ 10^32 ⇒ Q(A) ≥ 25`), against upstream `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/153.lean` @ `9097e2f9`.
**Scope of this round:** only the seven author-declared edits may have changed since Round 1; forbidden files (RESEARCH.md, HANDOFF.md, data/, scouting/, git history, session transcripts, other problems) were not read.

## Round 1 (condensed from `reviews/adversarial_omp.md`, VERDICT PASS)

1. **Statement fidelity — SURVIVES.** `lean/UPSTREAM_153.lean` byte-identical to the genuine upstream file at pinned commit `9097e2f9`; Section-6 copies character-identical; bridge proves `f = Erdos153.f := rfl` and `IsSidon = _root_.IsSidon := rfl` by kernel. ℕ-subtraction in `Q` exact via `Q_eq_upstream_body` (monotone `Nat.cast_sub` on `Set.Ico 1 card`); `Ico 1 t ↔ range (t−1)` bijection; infimum non-vacuous (`exists_sidon_of_card`); no degenerate case, no `10^32` parsing trick.
2. **Quantitative recomputation (exact `Fraction`, own parser) — ALL CONFIRMED.** `80·ΣH = 159200 = R + 13000` (ΣH = 1990); `hR_eq_r` = 731/32 both sides; `K_10(0) = 4368` → 436.8; all cert properties; all 32 Schur rows exact, min slack 11600; AM–GM 0 violations / λmax/R = 0.99902; final chain at n = 10^32 exact: herr1 = 2193/8000000, herr2 ≈ 8.7·10⁻³¹, 25.04 − errs ≥ 25.02, `25.02·n/(n+1) ≥ 25 ⟺ n ≥ 1250`.
3. **Logical structure — SURVIVES.** No lemma touches `f`/`liminf`; case split `D ≥ 2n²` / `D < 2n²` exhaustive; Step-B charging sound; 11 kernel `decide`s, zero `native_decide`/`sorry`/axioms; own compile accepted; `#print axioms` = `[propext, Classical.choice, Quot.sound]` (absence of `Lean.ofReduceBool` excludes `native_decide`).
4. **Checker — SURVIVES.** Data-only parsing of the Lean text; every property re-implemented; referee re-extracted tables from scratch; floats only in the labeled spectral cross-check; negative controls fire; n=14 minimizer Q = 338/35 < 25 honestly shown.
5–6. **Honesty/novelty/closing — SURVIVES.** PARTIAL everywhere; no `f(n) → ∞` claim; table conservative (self-constant 25 weaker than all cited); phantom 28.01 flagged and not relied on.
**Objections:** OBJ-1…3, 5, 6, 8 RESOLVED; OBJ-4 (external citations unopenable) and OBJ-7 (unhedged "first fully machine-checked") left as MINOR caveats. `OPEN_OBJECTIONS: 0 / VERDICT: PASS`.

## Round 2 — confirmation of fixes

Independent evidence gathered this session: full re-read of SUBMISSION.md, LITERATURE.md, manifest.json, `UPSTREAM_BRIDGE_153.lean`, `check.py`, `check_upstream_bridge.sh`; hygiene greps; diff of the upstream copy against the genuine checkout; all three mechanical commands re-run; a from-scratch exact recomputation (hand-copied tables, no check.py code).

| # | Declared change | Status | Evidence |
|---|---|---|---|
| 1 | SUBMISSION ref 2 → `FormalConjecturesForMathlib/Combinatorics/Basic.lean` | **RESOLVED** | Ref 2 now carries the corrected path. I verified against the pinned checkout (`HEAD = 9097e2f90e66d2f6244209cb1c07f7120d17ec53`): the directory is `FormalConjecturesForMathlib/Combinatorics/` (no `Combinators` exists in the listing) and `def IsSidon` sits at line 68 of `Combinatorics/Basic.lean`. Grep shows no stale `Combinators` string left in SUBMISSION/LITERATURE/manifest/lean/verify (only the old review file's historical OBJ-1 text). |
| 2 | Ref 9 cites directory `research/erdos-153-sidon-gaps/` | **RESOLVED** | Ref 9 = "C. Davis with Codex, `1337isnot1337/solved-conjectures`, commit `4cd55bbe…`, directory `research/erdos-153-sidon-gaps/` (`TWO-ENDPOINT-BUDGET.md`, `LOGARITHMIC-UPPER.md`, `PROFILES.md`, barrier notes)". Directory existence at that repo is independently corroborated by the cold review (`adversarial_neon.md` OBJ-3: files located live; 22.13 attribution doubly corroborated by Prieto's VERIFIED review and `GAPS.md`). Not load-bearing (proof is self-contained). |
| 3 | "first fully machine-checked" hedged | **RESOLVED** | SUBMISSION Summary pt 1: "to our knowledge the first *fully machine-checked* …"; LITERATURE §3(i): "to our knowledge the **first fully machine-checked** …". Both occurrences hedged; justification (problem page "Solution in Lean: no", five attempts, none formal) unchanged and consistent. This closes Round-1 OBJ-7. |
| 4 | AI disclosure names GLM-5.4 as second (cold) reviewer | **RESOLVED** | SUBMISSION disclosure: "DeepSeek Flash (`omp`) and, as a second family, a **GLM-5.4 cold subagent in a fresh context** performed blind adversarial reviews … the file name follows the pipeline's convention, the reviewer is GLM-5.4, not Gemini Neon". Accuracy cross-checked: `adversarial_neon.md` self-identifies in its own OBJ-2 as "performed by **GLM-5.4 (Zhipu) via OpenCode**, not Gemini Neon" and documents re-running the compile/bridge/checker — matching the disclosure's claim about both reviews. "Second family" is correct (Zhipu GLM ≠ DeepSeek ≠ Gemini). |
| 5 | manifest.json `tools_disclosure` names GLM-5.4, ≤ 400 chars | **RESOLVED** | Measured length **394 ≤ 400**. Content matches SUBMISSION's disclosure role-for-role; `claim: partial`, `lean_file`, `lean_theorem` all consistent with SUBMISSION. |
| 6 | check.py: exact `iroot4`, `pointwise_gap_quad` to d ≤ 3000 | **RESOLVED** | `iroot4` (line 193) is pure-integer bisection, docstring "no floating point". It is genuinely exercised: self-test positive control `final_chain_exact(10**32, R)` takes the default → `iroot4` path; negative control `fourth_root=10**6` fired (`wrong_fourth_root_rejected: true` in my run); `run_verify` uses the exact `10**8`. `math`/float usage confined to the labeled spectral cross-check. `verify_certificate_exact(…, d_max=3000)`; `verify/report.json` records `pointwise_gap_quad_checked_d_up_to: 3000`, verdict accepted. **My own independent recomputation** (tables hand-copied from `Erdos153.lean` lines 2603–2623, exact `Fraction`): 0 violations for all 32 p, 1 ≤ d ≤ 3000, plus large-d spot checks at d = 10⁶, 10⁹ via `10d² ≥ 2h_p d − (2j_p h_p − 10j_p²) + 10·e4(d)`. |
| 7 | Bridge docstring path corrected | **RESOLVED** | Docstring now reads `FormalConjecturesForMathlib/Combinatorics/Basic.lean`; file re-compiled by the bridge script this session — accepted, exit 0. |

**Nothing else changed in mathematical content.** `lean/Erdos153.lean` predates the doc edits (mtime 46 m vs ~1 m) and all evidence treats it as the file Round 1 audited: `diff` of `lean/UPSTREAM_153.lean` vs the genuine `153.lean` → identical; pinned HEAD exact; bridge `rfl` accepted against the genuine module; `check.py` re-parsed the Lean tables fresh and verified every certificate; my hand-copied tables reproduce every constant in SUBMISSION exactly (ΣH = 1990; 80·1990 = 159200 = 146200 + 13000; `hR_eq_r` = 731/32; R/3200 = 731/16; K_10(0) = 4368, min K_10 = 200; min Schur slack 11600; AM–GM c = W ratio 0.9990228, 50 random vectors 0 violations; herr1 = 2193/8000000 ≤ 1/100; herr2 ≈ 8.75·10⁻³⁰ < 10⁻²⁷; bound ≥ 2502/100; 2502/100·n/(n+1) ≥ 25 ⟺ n ≥ 1250; honest negatives: n = 10^16 → 22.2987, wrong root 10⁶ → 25.0126 < 25.02). Hygiene greps re-clean: no `sorry`/`native_decide`/`admit`/`axiom`/`unsafe`/`extern`/`implemented_by`; 12 `decide` hits = 11 kernel decides (10 `cert_*` + `K_10 0 = 4368` at line 3461) + 1 docstring mention; `set_option` lines only raise limits. `{3^k}` witness in LITERATURE §1 matches the Lean lemma (lines 151–154, `(Finset.range n).image (fun k => 3 ^ k)` with the base-3 uniqueness step) — and {3^k} is genuinely Sidon.

**(b) Commands re-run this session (all accepted):**
- `python3 verify/check.py --self-test` → `self_test_ok`; 4/4 positive controls, 8/8 negative controls true (9.5 s).
- `python3 verify/check.py --verify` → verdict `accepted`; report confirms min-row-slack and `pointwise_gap_quad_checked_d_up_to: 3000`.
- `bash verify/check_upstream_bridge.sh /root/lts-lean/formal-conjectures` → `verdict: accepted`, exit 0; axiom lines `[propext]`, `[propext, Classical.choice, Quot.sound]`, `[propext, Classical.choice, Quot.sound]` — all within the allowed set; no `sorry` in the build text.

**(c) Disclosure length/accuracy:** 394/400 chars; internally consistent with SUBMISSION and with the cold review's own self-identification (see item 4). The only unverifiable piece is the *model identity* of the `omp` Round-1 seat ("DeepSeek Flash") — an author attestation, same epistemic class as Round-1 OBJ-7, MINOR at most.

**(d) New objections introduced by the edits:** exactly one new concrete defect found — a stale documentation figure (OBJ-9 below). No overclaim, no mathematical change, no inconsistency between manifest/SUBMISSION/LITERATURE on claim type, constants, tables, or thresholds.

## Objections

- **OBJ-9 (NEW, MINOR):** SUBMISSION.md line 80 still says the checker verifies `pointwise_gap_quad` "for all $p$ and $d \le 400$", but `check.py` now checks `d ≤ 3000` (default `d_max=3000`, confirmed in `verify/report.json`). Stale figure left behind by this round's own edit; it *understates* the verification (no overclaim, nothing load-bearing). Resolution: not resolved in the artifacts; one-string doc fix. Severity MINOR.
- **OBJ-10 (carried from Round-1 OBJ-4, MINOR, narrowed):** External 2026-dated citations remain unverifiable from this referee environment (no network). The ref-9 directory fix and the phantom-citation flag are corroborated by the cold review's live checks; no external source is load-bearing (every use *lowers* the submission's credit). MINOR.
- **OBJ-11 (carried from Round-1 OBJ-7, MINOR, narrowed):** Reviewer-model identity attestations ("DeepSeek Flash" for the omp seat) and the — now hedged — verification-novelty claim cannot be exhaustively verified here; the hedge "to our knowledge" plus the documented problem-page state make the claim honest as stated. Immaterial to correctness. MINOR.

All seven declared fixes are present, correct, and verified; no FATAL or MAJOR objection is raised or carried. All Round-1 objections remain resolved or downgraded to MINOR caveats (OBJ-7 closed by the hedge).

```text
OPEN_OBJECTIONS: 0
VERDICT: PASS
```
