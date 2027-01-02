# Blind Adversarial Referee Report — Erdős Problem #1013 (Round 2 Re-Audit, PARTIAL Submission)

**Referee:** Independent blind adversarial referee (`omp` / DeepSeek V4.1 Flash)
**Date:** 2027-01-02
**Target bundle:** `/mnt/w/pods/mathmining/problems/erdos-1013/`
**Upstream statement audited:** `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/1013.lean`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean `v4.33.1`, 118 lines)

I independently re-audited the entire candidate bundle against the exact upstream statement, the Lean `v4.33.1` kernel, the independent computational verifier, and the cited literature. I also explicitly re-checked every prior Round 1 finding and looked for regressions introduced by the edits.

---

## 1. Round 1 Findings — Disposition

1. **MAJOR-1 (Goedgebeur 2020 Claim 8 paraphrase) — FIXED.**
   `LITERATURE.md` item 5 now correctly states: any hypothetical $(6,32)$-graph has maximum degree $\Delta(G)=6$; any hypothetical $(6,33)$-graph has $\Delta(G)\in\{6,7\}$; and removing a degree-6 vertex and its neighbourhood from an mtf $(6,32)$-graph leaves a $(5,25)$-graph with $\Delta\le 5$. The erroneous “4-regular $(5,25)$” phrase is gone everywhere. I re-opened `/tmp/goedgebeur2020.txt` (arXiv:1707.07581v3) and confirmed verbatim that Claim 8 reads “If a (6, 32)-graph exists, it must have maximum degree 6. If a (6, 33)-graph exists, it must have maximum degree 6 or 7,” and that removing a degree-6 vertex and its neighbourhood from an mtf `(6,32,6)`-graph yields a `(5,25,5)`-graph (with $\Delta\le5$, hence exactly $5$ by Brooks).
2. **MAJOR-2 (Corrupted `G25` graph6 string) — FIXED.**
   Both `RESEARCH.md` (line 24) and `SUBMISSION.md` (line 47) now use clean double-backtick code spans containing exactly the 51-character string `XFw@???pjAB?@JBiWw?_ECobFcBBG_v??Ggw`BAS?CFCAf@GSOE` (no backslash). I extracted the rendered code span from both Markdown files and verified byte-for-byte equality with `verify/check.py`'s `G25_GRAPH6`. `G22` is likewise byte-for-byte identical (40 chars). No stray escaping remains.
3. **MINOR-1 (Stale upstream line numbers) — FIXED.**
   `LITERATURE.md` now cites lines **44–45** (`h3` definition), **90–93** (`graver_yackel`), **101–104** (`variants.lower`), and **113–116** (`variants.upper`), all matching the pinned upstream file exactly.
4. **MINOR-3 (Table 1 vs. Lemma 1 attribution) — FIXED.**
   `LITERATURE.md` item 6 and `RESEARCH.md`/`SUBMISSION.md` tables now distinguish Exoo–Goedgebeur (2019) Table 1 ($k=6,7,8$) from iteration of Lemma 1 ($k=9,\dots,12$). I re-checked `/tmp/eg2019.txt`: Table 1 gives $n_4(6)\ge32$, $n_4(7)\ge41$, $n_4(8)\ge51$, and Lemma 1 is exactly $n_g(k)\ge n_g(k-1)+\max(k,\lceil 3(k-2)/2\rceil)+1$; iterating from $51$ yields $63,76,91,107$.
5. **MINOR-4 (Qualifier on `h3_quarter_lower`; conditional manifest note) — FIXED.**
   `SUBMISSION.md` item 2 now explicitly says `h3_quarter_lower` strictly strengthens `graver_yackel` while remaining weaker than the known Davies–Illingworth constant $1/2$ in `erdos_1013.variants.lower`. `manifest.json` `notes` now explicitly labels the Ramsey table conditional (“plus conditional Ramsey table ... given h3(6) >= 33 & published R(3,t) upper bounds”).
6. **MINOR-5 & MINOR-6 (Jensen–Royle attribution; witness novelty/reproducibility wording) — FIXED.**
   `LITERATURE.md` item 5 cites Jensen–Royle (1995) for $h_3(5)=22$; `SUBMISSION.md` and `RESEARCH.md` describe `G22`/`G25` as independently generated labelled witnesses matching $h_3(5)=22$ rather than new existence theorems, and disclose that they are verified directly as concrete graph6 instances rather than replayed from a fixed PRNG seed. No overstatement of novelty remains.

No regressions were introduced by the edits.

---

## 2. Independent Mechanical Checks Performed

### 2.1 Lean kernel, upstream type match, axioms — PASS
Ran from `/mnt/w/pods/mathmining`:

```bash
tools/check_lean.sh \
  --file problems/erdos-1013/lean/Erdos1013.lean \
  --theorem Erdos1013Proof.erdos_1013_graver_yackel \
  --upstream-import 'FormalConjectures.ErdosProblems.«1013»' \
  --upstream-decl Erdos1013.erdos_1013.variants.graver_yackel \
  --json /tmp/referee_omp_r2_1013.json
```

- Exit code `0`; `verdict: "accepted"`; `reason: "ok"`; `error_lines: []`; axioms `["propext", "Classical.choice", "Quot.sound"]`.
- `/tmp/referee_omp_r2_1013.json` was deleted after inspection.
- `RESEARCH.md` metadata matches the file exactly: **1,716 lines**, **90,617 bytes**, SHA-256 `e16741566c9af9c8604571cac110e6eb50a28a27bdf9a6617f79166c6280de89`.
- Static scan of `lean/Erdos1013.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `debug.` returned no matches.
- All quoted Lean declaration line numbers in `RESEARCH.md` match the actual file (`triangleFree_iff` 32, `mycielski` 162, `h3_ramsey_boot` 523, `h3_ramsey_table` 535, `le_h3` 581, `shearerG_nonpos` 741, `shearerF_tangent` 754, `shearer_ode` 831, `shearerF_antitone` 888, `shearerF_eq_of_gt_one` 918, `shearerF_ge_inv_add_one` 969, `shearerF_ge_log_sub_one_div` 980, `triangleFree_delete_closedNbhd_deg_sum` 1001, `shearer_indep_bound` 1117, `triangleFree_exists_indep_shearer` 1355, `triangleFree_exists_indep_log` 1413, `h3_quad_lower` 1459, `h3_quarter_lower` 1523, `erdos_1013_graver_yackel` 1693).
- Re-audited the Lean source in full: no `sInf ∅` loophole (Mycielski proves `h3_set_nonempty` for every $k$); `h3 0 = 0` explicit; `CliqueFree 3` proven equivalent to triangle-freeness; `shearer_indep_bound` has an exact singularity-free integral representation, FTC-based ODE, tangent convexity, deletion double-counting, and Cauchy–Schwarz variance step; `h3_quarter_lower` and `erdos_1013_graver_yackel` are mathematically valid; `h3_ramsey_table` takes `h6 : 33 ≤ h3 6` and all eight `Ramsey3Upper` predicates as explicit hypotheses only (no new axioms).
- All 17 declaration names in `verify/axioms_all.txt` exist in `Erdos1013.lean`; the committed axiom audit is consistent with the kernel output.
- `verify/lean_report.json` matches the fresh check result.

### 2.2 Independent computational verifier — PASS
- Ran `python3 problems/erdos-1013/verify/check.py --self-test`: exit `0`, both positive controls (`C5`, `Grotzsch`) pass, all five negative controls pass (`G22` added triangle rejected; `G22` deleted vertex 4-colourable rejected; corrupted coloring rejected; `h6=32` fails to reach 43; inflated target 44 rejected).
- Independently re-executed all verifier computations in memory (without overwriting `verify/report.json`) and confirmed exact agreement with committed `verify/report.json`:
  - Ramsey fixed point from $h_3(6)\ge33$: `{6:33, 7:43, 8:54, 9:66, 10:80, 11:95, 12:111}`; explicit 13-step chain passes; strictly exceeds Exoo–Goedgebeur baseline for every $k=7..12$.
  - Shearer symbolic `sympy` ODE residual zero; numerical Simpson (20,000 subintervals) max closed-form error $2.47\times10^{-14}$, max ODE error $4.97\times10^{-12}$, min tangent gap $0.0$, log bound true, mutated-sign ODE negative control detected.
  - Witnesses verified via from-scratch graph6 decoder + `networkx` cross-check, triangle count, explicit $k$-coloring check, and two SAT solvers (`Cadical195`, `Glucose42`):
    - `C5`: $n=5,m=5$, triangles $0$, $\chi=3$;
    - `Grötzsch M(C5)`: $n=11,m=20$, triangles $0$, $\chi=4$;
    - `G22`: $n=22,m=72,\delta=5,\Delta=8,\alpha=8$, triangles $0$, $\chi=5$;
    - `G25`: $n=25,m=86,\delta=6,\Delta=7,\alpha=8$, triangles $0$, $\chi=5$.
- Inspection confirms `verify/check.py` does not reuse C++ search code; it contains its own graph6 decoder, clean 1-hot CNF encoding, two independent SAT backends, positive controls, and five negative controls.

### 2.3 Scope, honesty, disclosure, and live status — PASS
- `manifest.json` sets `"claim": "partial"`; `SUBMISSION.md` and `LITERATURE.md` explicitly state that `parts.i` and `parts.ii` remain open; `RESEARCH.md` contains an honest `WALL:` explaining that the $1/2$ constant requires the Molloy/Davies–Illingworth machinery.
- `manifest.json` `tools_disclosure` is 351 characters ($\le400$), contains no `TODO`, and matches the AI/tooling disclosure in `SUBMISSION.md`.
- Live pages re-fetched on 2027-01-02:
  - `erdosproblemaday.com/problem/1013`: still **OPEN**.
  - `erdosproblemaday.com/report/1013`: confirms the $33\le h_3(6)\le40$ derivation from Goedgebeur 2020 Claim 8 + Abrishami–Erfanian 2023 Theorem 3, and the asymptotic coefficients $1/2$ and $2$.
  - `erdosproblemaday.com/submission/n2vb8b`: jartox11's 2026-12-21 PARTIAL submission, which does not change $h_3(6)$ bounds; no overlap with this bundle's Lean asymptotic/Shearer/Ramsey claims.
- No prior Lean 4 formalization of the claimed results was found in `formal-conjectures` or on EPD.

### 2.4 Literature verification — PASS (with two non-blocking bibliographic typos below)
Opened/checked the primary sources and quotes:
- Goedgebeur (2020, `arXiv:1707.07581v3`): Claim 8 exact; $32\le h_3(6)\le40$; $h_3(7)\ge41$; Table 1 confirms no $(5,n)$-graph with $\Delta<7$ for $n=22,23,24$; Jensen–Royle $h_3(5)=22$.
- Exoo–Goedgebeur (2019, `arXiv:1805.06713v4`): Table 1 values and Lemma 1 recurrence exact.
- Goedgebeur–Radziszowski (2013, `arXiv:1210.5826v4`): $R(3,10)\le42$, $R(3,11)\le50$, $R(3,13)\le68$, $R(3,14)\le77$, $R(3,15)\le87$, $R(3,16)\le98$; $R(3,12)\le59$ from Lesser; $R(3,8)=28$, $R(3,9)=36$.
- Shearer (1983), Davies–Illingworth (2022), Hefty–Horn–King–Pfender (2025), Abrishami–Erfanian (2023) Theorem 3 wording and journal data checked.

---

## 3. Remaining Findings (all MINOR, non-blocking)

### [MINOR-1] Exoo–Goedgebeur (2019) DMTCS article number misstated (`LITERATURE.md`, line 56)
`LITERATURE.md` item 6 cites “Discrete Mathematics & Theoretical Computer Science 21(3) **#17**”. The published DMTCS header (`arXiv:1805.06713v4` PDF and DMTCS metadata) is **DMTCS vol. 21:3, 2019, #9**. The title, authors, journal, volume/issue, year, and arXiv identifier are all correct, so the citation is unambiguous and the mathematical attribution is unaffected; this is a bibliographic typo only. Suggest changing `#17` to `#9`.

### [MINOR-2] Ramsey lower-bound parenthetical author name (`LITERATURE.md`, line 52)
`LITERATURE.md` item 4 writes “$R(3,8)=28$ (McKay–**Min** 1992)”. The 1992 paper is by Brendan D. McKay and **Zhang Ke Min** (commonly cited as McKay–Zhang; the Goedgebeur–Radziszowski text itself says “McKay and Zhang”). “McKay–Min” drops the family name of the second author. Again the numeric bound $R(3,8)=28$ is correct and the parenthetical is provenance only; suggest changing `McKay–Min` to `McKay–Zhang`.

No FATAL or MAJOR findings remain.

---

## 4. Overall Judgment

All prior Round 1 objections are fully resolved. The Lean core is kernel-verified with standard axioms only, matches the exact upstream `graver_yackel` declaration type, and closes the `sInf`/degenerate-case loopholes. The independent Python verifier passes positive and negative controls and reproduces the committed report, including dual-SAT verification of the labelled `G22`/`G25` witnesses whose graph6 strings are now correctly rendered in all prose. Literature claims are accurately paraphrased and properly separated into unconditional theorems versus the explicitly conditional `h3_ramsey_table`. The only residual defects found in Round 2 are two cosmetic bibliographic typos that do not affect any mathematical claim, verification, or scope statement.

OPEN_OBJECTIONS: 0
VERDICT: PASS
