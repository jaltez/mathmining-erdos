# Independent Blind Adversarial Review (Round 2) — Erdős Problem #1013

**Seat:** Cold Gemini Neon (Independent Mathematical Referee)  
**Target Bundle:** `/mnt/w/pods/mathmining/problems/erdos-1013/`  
**Claim Type Audited:** `PARTIAL` (`verification_mode: "both"`)  
**Upstream Reference:** `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/1013.lean` (commit `9097e2f9`)

---

## 1. Executive Summary

A full Round 2 independent re-audit was performed over `manifest.json`, `LITERATURE.md`, `RESEARCH.md`, `SUBMISSION.md`, `lean/Erdos1013.lean`, `verify/check.py`, `verify/report.json`, `verify/lean_report.json`, `verify/axioms_all.txt`, and upstream `FormalConjectures/ErdosProblems/1013.lean`.

All six Round 1 findings (both MAJOR objections and all MINOR items across both blind seats) have been cleanly resolved in the documentation and metadata with zero regressions introduced. Mechanical verification was independently re-executed:
- `tools/check_lean.sh` passed (`verdict: "accepted"`, zero errors/warnings, exact definitional type match against `Erdos1013.erdos_1013.variants.graver_yackel`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- A live independent `#print axioms` audit across all 17 theorems in `Erdos1013Proof` under Lean `v4.33.1` matched `verify/axioms_all.txt` byte-for-byte with zero stderr/warnings and zero nonstandard axioms.
- `verify/check.py --self-test` passed all positive and negative controls, and an independent third-solver check (`networkx` + `Minisat22`, not importing `verify/check.py`) independently confirmed all invariants of `G22` and `G25`.

No **FATAL** or **MAJOR** objections remain. Two benign cosmetic **MINOR** notes (untouched internal comments/labels in code) are recorded for completeness.

---

## 2. Verification of Prior Round 1 Fixes

| Round 1 Item | Status | Independent Verification Notes |
|---|---|---|
| **MAJOR-1 (Seat B) / MINOR-2 (Seat A):** Goedgebeur (2020) Claim 8 & Abrishami–Erfanian (2023) Theorem 3 in `LITERATURE.md` | **FIXED** | `LITERATURE.md` (§3, items 5 & 9) now accurately states Goedgebeur (2020) Claim 8 ($\Delta(G) = 6$ for any hypothetical $(6,32)$-graph; $\Delta(G) \in \{6,7\}$ for $(6,33)$; deleting $N[v]$ of a degree-6 vertex in an mtf $(6,32)$-graph yields a $(5,25)$-graph with $\Delta \le 5$) and Abrishami–Erfanian (2023) Theorem 3 (Reed's bound holds for triangle-free graphs on $\le 32$ vertices with $\chi \ne 5$, giving $6 \le \lceil (6+2+1)/2 \rceil = 5$, hence $h_3(6) \ge 33$). Explicitly flagged as an input hypothesis `(h6 : 33 ≤ Erdos1013.h3 6)` in `h3_ramsey_table`, never an axiom. Verified against primary literature. |
| **MAJOR-2 (Seat B):** Corrupted `G25` graph6 string with `\` inside single backticks in `RESEARCH.md` & `SUBMISSION.md` | **FIXED** | Both `RESEARCH.md` (line 24) and `SUBMISSION.md` (line 47) now wrap `G25` in double-backtick Markdown code spans: `` ``XFw@???pjAB?@JBiWw?_ECobFcBBG_v??Ggw`BAS?CFCAf@GSOE`` ``, matching `G25_GRAPH6` in `verify/check.py` byte-for-byte with no stray backslash escape. `G22` also matches byte-for-byte across all three files. |
| **MINOR-1 (both seats):** Stale upstream line numbers in `LITERATURE.md` | **FIXED** | Directly verified against `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/1013.lean` (commit `9097e2f9`): `h3` is lines 44–45, `variants.graver_yackel` is lines 90–93, `variants.lower` is lines 101–104, `variants.upper` is lines 113–116. All exact matches. |
| **MINOR-3 (Seat A):** Distinguish Exoo–Goedgebeur (2019) Table 1 (`k = 6..8`) from iterating Lemma 1 (`k = 9..12`) | **FIXED** | `LITERATURE.md`, `RESEARCH.md`, and `SUBMISSION.md` all cleanly separate Table 1 ($k = 6, 7, 8$ / $7, 8$) from iterating Lemma 1 ($n_4(k) \ge n_4(k-1) + \max(k, \lceil 3(k-2)/2 \rceil) + 1$ for $k = 9\dots 12$: $51+12=63$, $63+13=76$, $76+15=91$, $91+16=107$). See cosmetic MINOR-1 below for the untouched Lean docstring. |
| **MINOR-4 (Seat A):** Clarify `h3_quarter_lower` vs. `graver_yackel` and `variants.lower`; mark `h3_ramsey_table` conditional in `manifest.json` | **FIXED** | `SUBMISSION.md` (§1, item 2) clarifies that `h3_quarter_lower` strictly strengthens `graver_yackel` unconditionally in Lean 4 while remaining weaker than the known $1/2$ constant in `erdos_1013.variants.lower`. `manifest.json` (`notes`) explicitly marks the Ramsey table as conditional on `h3(6) >= 33` and published $R(3, t)$ upper bounds. |
| **MINOR-5 & MINOR-6 (Seat A):** Cite Jensen–Royle (1995) for $h_3(5) = 22$ and clarify `G22`/`G25` status | **FIXED** | Jensen–Royle (1995) is cited in `LITERATURE.md`, `RESEARCH.md`, and `SUBMISSION.md`. `RESEARCH.md` and `SUBMISSION.md` explicitly describe `G22` and `G25` as independently generated labeled instances verified directly as concrete graph6 witnesses (not new existence theorems or PRNG replays). See cosmetic MINOR-2 below for untouched labels in `verify/check.py`. |

---

## 3. Independent Mechanical & Mathematical Checks

### 3.1 Lean 4 Formalization (`lean/Erdos1013.lean`)
- **File Integrity & Metadata:** Confirmed `1,716` lines, `90,617` bytes, SHA-256 `e16741566c9af9c8604571cac110e6eb50a28a27bdf9a6617f79166c6280de89` (matches `RESEARCH.md` exactly). Lean toolchain confirmed as `leanprover/lean4:v4.33.1`. Upstream `formal-conjectures` commit confirmed as `9097e2f9`.
- **Static Hygiene:** Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` in `lean/Erdos1013.lean`.
- **Upstream Type Match & Kernel Check:** Re-ran:
  ```bash
  tools/check_lean.sh --file problems/erdos-1013/lean/Erdos1013.lean \
    --theorem Erdos1013Proof.erdos_1013_graver_yackel \
    --upstream-import 'FormalConjectures.ErdosProblems.«1013»' \
    --upstream-decl Erdos1013.erdos_1013.variants.graver_yackel \
    --json /tmp/referee_neon_r2_1013.json
  ```
  Result: exit code `0`, `verdict: "accepted"`, `reason: "ok"`, `axioms: ["propext", "Classical.choice", "Quot.sound"]`, `error_lines: []` (temp JSON cleaned up afterward). Matches `verify/lean_report.json`.
- **Full 17-Theorem Axiom Audit:** Independently executed `#print axioms` in `lake env lean` on all 17 exported theorems in `Erdos1013Proof`: exit code `0`, empty `stderr`, 17 lines of `stdout` matching `verify/axioms_all.txt` exactly; every theorem depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Proof & Statement Soundness Audit:**
  - `sInf` nonemptiness is genuinely established via `exists_triangleFree_chromaticNumber_eq` (Mycielski construction), closing any `Nat.sInf ∅ = 0` loophole.
  - `Ramsey3Upper t R` faithfully encodes $R(3, t) \le R$ (every triangle-free graph on $n \ge R$ vertices has an independent set of size $\ge t$), and `h3_ramsey_table` quantifies over `h6` and `hR8..hR16` as explicit theorem parameters (zero custom axioms). Every step in the arithmetic chain ($33 \to 41 \to 42 \to 43 \to 53 \to 54 \to 65 \to 66 \to 78 \to 80 \to 94 \to 95 \to 110 \to 111$) is valid and uses published bounds from Goedgebeur–Radziszowski (2013, `arXiv:1210.5826v4` / Lesser).
  - `shearerF` via $\int_0^1 \frac{1-t}{1+(x-1)t}\,dt$ ($x > 0$) and $f(0) = 1$ matches Shearer's 1983 function identically for all $x \ge 0$ (checked algebraically at $x = 0$, $0 < x < 1$, $x = 1$, and $x > 1$). The FTC proof of `shearer_ode`, integrand-positivity proof of `shearerF_tangent`, ordered-edge partition `triangleFree_delete_closedNbhd_deg_sum`, and strong induction `shearer_indep_bound` are mathematically clean and loophole-free.
  - All 15 individual declaration line numbers and all 7 node line ranges cited in `RESEARCH.md` were programmatically verified against `lean/Erdos1013.lean`.

### 3.2 Computational Verification (`verify/check.py` & Independent Third-Solver Check)
- **Self-Test Re-run:** `python3 problems/erdos-1013/verify/check.py --self-test` exited with code `0`, confirming `positive_control_passed: true` (`C5`, `Grotzsch`) and `negative_controls_passed: true` (added triangle rejected, vertex deletion becomes 4-colorable & rejected, corrupted coloring rejected, downgrading $h_3(6)$ to $32$ reaches only $41 < 43$, and inflated target $44$ rejected).
- **Independent Witness Verification (`Minisat22` + `networkx`, without importing `check.py`):**
  - `G22`: $n = 22$, $m = 72$, $\delta = 5$, $\Delta = 8$, `triangles = 0`, $\alpha = 8$, 4-colorability `UNSAT`, explicit valid 5-coloring verified edge-by-edge.
  - `G25`: $n = 25$, $m = 86$, $\delta = 6$, $\Delta = 7$, `triangles = 0`, $\alpha = 8$, 4-colorability `UNSAT`, explicit valid 5-coloring verified edge-by-edge.
  All invariants match `RESEARCH.md`, `SUBMISSION.md`, and `verify/report.json`.

### 3.3 Novelty, Scope, and Disclosure
- Scope is honestly declared as `PARTIAL`; main open questions (`erdos_1013.parts.i` and `parts.ii`) and the `1/4` vs. `1/2` gap against Davies–Illingworth (`variants.lower`) are clearly disclosed.
- AI contributions and mechanical verifiers are explicitly and consistently disclosed across `manifest.json` and `SUBMISSION.md`.

---

## 4. Remaining Findings

### FATAL
None.

### MAJOR
None.

### MINOR (Non-Blocking Cosmetic Notes)
1. **MINOR-1 (`lean/Erdos1013.lean`, line 529 docstring):** The doc comment above `h3_ramsey_table` still writes `Exoo–Goedgebeur (2019) Table 1 (41, 51, 63, 76, 91, 107)` without explicitly separating Table 1 ($k = 7, 8$) from iterating Lemma 1 ($k = 9\dots 12$). All prose documentation (`LITERATURE.md`, `RESEARCH.md`, `SUBMISSION.md`) already makes this distinction accurately, and leaving `Erdos1013.lean` untouched preserves its audited SHA-256.
2. **MINOR-2 (`verify/check.py` lines 13, 70, 521–522 & `verify/report.json` witness labels):** Internal code comments and JSON witness names retain `"freshly discovered"` / `"G22_discovered"` / `"G25_Delta7_discovered"`, whereas the prose documents accurately characterize them as independently generated labeled instances matching Jensen–Royle's (1995) $h_3(5) = 22$. Purely cosmetic; no mathematical or epistemic overclaim in the submission text.

---

OPEN_OBJECTIONS: 0
VERDICT: PASS
