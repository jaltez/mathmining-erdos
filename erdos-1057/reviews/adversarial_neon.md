# Blind Adversarial Audit — Erdős Problem #1057 (Cold Referee Review)

- **Audited bundle:** `/mnt/w/pods/mathmining/problems/erdos-1057/`
- **Audited files:** `manifest.json`, `LITERATURE.md`, `RESEARCH.md`, `SUBMISSION.md`, `lean/UPSTREAM_1057.lean`, `lean/UPSTREAM_Carmichael.lean`, `lean/Erdos1057Solved.lean`, `verify/lean_report.json`, `verify/statement_bridge.lean`, `experiments/sanity1057.py`, `experiments/sanity1057_output.json`
- **Audit date (UTC):** `2027-01-02T14:09:44Z`

---

## 1. Statement Fidelity & Loophole Audit

1. **Definition match (`IsCarmichael` and `Erdos1057.carmichaelCounting`):**
   - `lean/UPSTREAM_Carmichael.lean` (SHA-256 `ba4b97709516e66296b989b826d1d3f4e2989ba0ebce323f25d3baefd2c0ad51`, 1,021 bytes, 37 lines) defines:
     ```lean
     def IsCarmichael (n : ℕ) : Prop :=
       ∀ b ≥ 1, n.Coprime b → n.FermatPsp b
     ```
   - `lean/UPSTREAM_1057.lean` (SHA-256 `b745b583e5bca11bdfdc85ff32e7ba32c26f1762af0fc0c07cd90912b34bfc39`, 3,784 bytes, 115 lines) defines:
     ```lean
     noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
       ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)
     ```
     and states `Erdos1057.erdos_1057 : Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1)`.
   - `lean/Erdos1057Solved.lean` reproduces `IsCarmichael` (lines 31–32) and `Erdos1057.carmichaelCounting` (lines 40–41) verbatim and proves `Erdos1057.erdos_1057_solution` (lines 393152–393155) via `Bounty.target.mp True.intro`, stripping the legacy `True ↔` wrapper cleanly.
2. **Independent execution of `verify/statement_bridge.lean`:**
   - Re-ran `cd /root/lts-lean/formal-conjectures && ~/.elan/bin/lake env lean /mnt/w/pods/mathmining/problems/erdos-1057/verify/statement_bridge.lean`: **exited 0** with zero errors or warnings.
   - All three checks (`_root_.IsCarmichael`, `Erdos1057.carmichaelCounting`, and `type_of% @Erdos1057.erdos_1057`) hold by `rfl` against pinned `FormalConjectures.ErdosProblems.«1057»`.
3. **Loophole checks:**
   - *Degenerate `n = 0, 1` and primes:* `b = 1` satisfies `b ≥ 1` and `n.Coprime 1` for all `n : ℕ`, forcing `n.FermatPsp 1`, which requires `¬ n.Prime ∧ 1 < n`. Hence `IsCarmichael` is false on `0`, `1`, and all primes.
   - *`ℕ` subtraction underflow:* Inside `isCarmichael_of_korselt` (lines 171528–171533), `n.FermatPsp b` unfolds to `n ∣ b ^ (n - 1) - 1 ∧ ¬ n.Prime ∧ 1 < n`. Because `b ≥ 1`, `b ^ (n - 1) ≥ 1`, so `n ∣ b ^ (n - 1) - 1` is equivalent to `b ^ (n - 1) ≡ 1 [MOD n]` with no `ℕ`-subtraction trap.
   - *`Set.ncard` finiteness:* `{n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}` is bounded by `⌊x⌋₊` (empty for `x < 0`), hence always finite.
   - *`Real.log 0 = 0`:* Irrelevant `atTop`, since `C(x) ≥ 1` for `x ≥ 561` and `Real.log x > 0` for `x > 1`.
   - *Shadowing check:* Verified zero redefinitions of `FermatPsp`, `LFunction`, `DirichletCharacter`, `Real.log`, `Set.ncard`, or `Filter.Tendsto` inside `lean/Erdos1057Solved.lean`.

---

## 2. Static Hygiene, Hashes, Line Counts & Mechanical Verification Audit

1. **File integrity & hashes (independently recomputed):**
   - `lean/Erdos1057Solved.lean`: `17,720,204` bytes, `393,157` lines, SHA-256 `1ff0d316ae484eb96a846b53eb38069fdbabb384cb806eaa5aa500cd7eb1060c` — matches `SUBMISSION.md` exactly.
   - `lean/UPSTREAM_1057.lean`: `3,784` bytes, `115` lines, SHA-256 `b745b583e5bca11bdfdc85ff32e7ba32c26f1762af0fc0c07cd90912b34bfc39` — matches `SUBMISSION.md` exactly.
   - `lean/UPSTREAM_Carmichael.lean`: `1,021` bytes, `37` lines, SHA-256 `ba4b97709516e66296b989b826d1d3f4e2989ba0ebce323f25d3baefd2c0ad51` — matches `SUBMISSION.md` exactly.
2. **Comment-and-string-stripped static hygiene scan of `lean/Erdos1057Solved.lean`:**
   - Single import: `import Mathlib` (line 1).
   - **0 matches** for each of: `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `axiom`, `unsafe`, `set_option debug.`, `set_option` (0 total), `TaskSupport`, `fcTypeOfName`, `opaque`, `partial`, `syntax`, `macro`, `elab`, `run_cmd`, `#eval`, `#reduce`, `Lean.Meta`, `Lean.Elab`, `add_decl`.
   - Exactly **17 code occurrences** of the expanded target `(True ↔ Filter.Tendsto (fun x : ℝ ↦ Real.log (Erdos1057.carmichaelCounting x) / Real.log x) Filter.atTop (nhds 1))` (plus 1 in the header comment at line 20), matching the adaptation log in `SUBMISSION.md`.
3. **Forensic audit of `verify/lean_report.json`:**
   - Reports `"verdict": "accepted"`, `"reason": "ok"`, `"theorem": "Erdos1057.erdos_1057_solution"`, `"axioms": ["propext", "Classical.choice", "Quot.sound"]`, `"error_lines": []`.
   - Cross-checked all **11 deprecation warnings** in `log_tail` (lines `386750`, `387156`, `387157`, `387173` ×2, `388129`, `388136` ×2, `389988`, `391430`, `391433`) against `lean/Erdos1057Solved.lean`: **11/11 match** the exact deprecated identifier (`if_pos`, `dif_pos`, `dif_neg`, `if_neg`, `if_true`, `if_false`) at the exact line and 0-indexed column reported by Lean. This confirms `verify/lean_report.json` was produced directly from the exact 393,157-line file on disk without post-check tampering.
4. **Quantitative check of parameter inequalities:**
   - Independently checked in exact rational arithmetic (`fractions.Fraction`) that `e = min(ε/16, (1-β)/16, 1/32)`, `δ = e/8`, `η = ν = e`, `σ = e/16` (lines 201721–201736) satisfy all inequalities `0 < δ < 1/16`, `2δ + 4σ < η < 1 - σ`, `β + 2δ + 2σ < 1`, and `1 - ε < ((1 - ν)/(1 + ν))(1 - η - 2σ)` for `β = 95/96` and arbitrary `ε > 0`.

---

## 3. Computational Sanity Script Audit (`experiments/sanity1057.py`)

- Re-ran `python3 problems/erdos-1057/experiments/sanity1057.py`: **exited 0**, reproducing `experiments/sanity1057_output.json` identically (`status: "PASS"`).
- Audited `is_carmichael_definition` and `is_carmichael_korselt`: mathematically exact, pure integer arithmetic (`pow(b, n - 1, n)` and smallest-prime-factor sieve). Negative control handling for `314721 = 561^2` directly verifies `gcd(314721, 2) = 1` and `2^314720 mod 314721 ≠ 1`, which validly falsifies `IsCarmichael 314721`.
- Independently recomputed Carmichael numbers via sieve-free trial division: verified all 43 listed numbers up to `10^6` and confirmed full enumeration up to `10^5` (16 numbers). Exact counts match OEIS A006931 (`C(10^3) = 1`, `C(10^4) = 7`, `C(10^5) = 16`, `C(10^6) = 43`) and reported `log C(x) / log x` ratios (`0.0`, `0.211275`, `0.240824`, `0.272245`) match `round(math.log(C)/math.log(x), 6)` to all 6 decimal places.

---

## 4. Citation, Attribution & Disclosure Audit

- **Prior-art & live external verification:**
  - `JENW1N/erdos1057-lean` commit `fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3`: verified live via GitHub API (`standalone/Challenge.lean` size `17,716,380` bytes; README confirms SHA-256 `20df80a9cba8503fe6cfceeccc6de2e7b7db94beb0532eed064ca1e2a65ff667` and exact author list Jensen Kohlmeyer, Liam Kruer, Will Howe, Grant Huffman).
  - `TheJustinSunPrize/awards#4874`: verified live (`state: open`, `merged: False`, created `2026-10-08T18:29:28Z`, updated `2026-10-10T05:40:13Z`).
  - `arXiv:2612.25606v2` (Andrew Granville with Claude, submitted `2026-12-15`, revised `2026-12-18`): verified live on `arxiv.org`; abstract confirms it is a second proof citing `[KKHH]`.
  - `arXiv:2211.09641v1` (Jared Duker Lichtman, `2022-11-14`) and all 7 secondary arXiv preprints in `LITERATURE.md` (`2611.33446`, `2611.21013`, `2610.02550`, `2611.24275`, `2611.02054`, `2610.26065`, `2610.24042`): all 8 verified live on `arxiv.org` with exact matching authors and topics. Zero phantom citations.
  - `erdosproblemaday.com/problem/1057`: verified live (`OPEN`, database updated `2025-09-28`, 0 reader submissions, site working report `JUL 29, 2026` marked `PARTIAL` with `C(10^9) = 646` and asymptotic problem open).
- **AI disclosure & `manifest.json`:**
  - `manifest.json` `tools_disclosure` is **366 characters** (`≤ 400` limit) and accurately discloses both the prior authors/OpenAI Codex and the current verification/adaptation role.
  - Attribution honesty is thorough across `LITERATURE.md`, `RESEARCH.md`, `SUBMISSION.md`, and the header of `lean/Erdos1057Solved.lean`: every document explicitly disclaims original mathematical discovery and credits Kohlmeyer–Kruer–Howe–Huffman (with OpenAI Codex) and Granville–Claude.

---

## 5. Objections

- **OBJ-1 (`MINOR`) — Future `created_at` timestamp in `manifest.json`:**
  `manifest.json` line 3 sets `"created_at": "2027-01-02T14:55:00+00:00"`, which is ~45 minutes ahead of the actual UTC clock at audit time (`2027-01-02T14:09:44Z`). Minor metadata inaccuracy with no mathematical or verification impact.
- **OBJ-2 (`MINOR`) — Imprecise line-number / declaration labels in `RESEARCH.md` and `SUBMISSION.md`:**
  Four line citations point to an adjacent or distinct declaration rather than the exact named symbol:
  1. `RESEARCH.md` line 40 cites `` `actual_zero_free` (lines 354511, 356150) ``; line 354511 is `theorem actual_zero_free`, whereas line 356150 is `theorem target_of_actual_zero_free_and_candidate_half_active_blocks` (which invokes `actual_zero_free` on line 356152).
  2. `RESEARCH.md` line 41 cites `` `wideAmbientPrimeCancellation_of_zero_free` (lines 260808, 355155) `` alongside the `95/96` exponent; line 355155 (`Bounty.WeakZeroFree.wideAmbientPrimeCancellation_of_zero_free`) gives `95/96` from `23/24`, whereas line 260808 (`Bounty.wideAmbientPrimeCancellation_of_zero_free`) is the separate unused `31/32` declaration assuming `PrimitiveZeroFreeHalfPlane`.
  3. `RESEARCH.md` line 46 cites `` `WideSmoothShiftedPrimeSupply` (lines 249057, 249094) ``; line 249057 is `def WideSmoothShiftedPrimeSupply`, whereas line 249094 is `theorem wide_smooth_supply_rescaled`.
  4. `SUBMISSION.md` line 32 attributes the `β = 95/96` twisted von Mangoldt bound to `` (`actual_zero_free`, line 354511) ``; line 354511 states `PrimitiveZeroFreeRightOf (23 / 24)`, while the `95/96` twisted von Mangoldt bound is `primitive_twistedPsi_power_saving` at line 354516.
  All cited lines exist and belong to the described proof chain; none affects formal validity.
- **OBJ-3 (`MINOR`) — Cross-version Lean/Mathlib bridge (`v4.35.0-rc2` vs `v4.33.1`) and blank `lean_upstream_*` fields:**
  `lean/Erdos1057Solved.lean` was kernel-checked under Lean `v4.35.0-rc2` (Mathlib `0653561`) using verbatim standalone copies of `IsCarmichael` and `Erdos1057.carmichaelCounting`, while `verify/statement_bridge.lean` checked definitional equality (`rfl`) against pinned `FormalConjectures` `9097e2f9` under Lean `v4.33.1`, leaving `lean_upstream_import` and `lean_upstream_decl` empty in `manifest.json`. Equivalence across those two Mathlib commits therefore relies on the stability of `Nat.FermatPsp`, `Set.ncard`, `Real.log`, `Filter.Tendsto`, and `nhds` (directly corroborated for `Nat.FermatPsp` by `isCarmichael_of_korselt` at lines 171528–171533). Transparently documented and justified by the toolchain gap.
- **OBJ-4 (`MINOR`) — Prior public resolution disclosed under `"claim": "solved"`:**
  Per rubric §4, note explicitly that the underlying proof of Erdős #1057 is already publicly known (Kohlmeyer–Kruer–Howe–Huffman, Oct 2026; independent second proof by Granville with Claude, `arXiv:2612.25606v2`, Dec 2026). Because `erdosproblemaday.com/problem/1057` still lists the problem as `OPEN` with 0 reader submissions, `FormalConjectures` `9097e2f9` still has `sorry`, and the bundle prominently and accurately disclaims originality while attributing all prior work, this is not a misconduct or novelty-concealment defect.

---

## Summary Verdict

No `FATAL` or `MAJOR` objections were found. The Lean 4 proof of the exact pinned Formal Conjectures statement `Erdos1057.erdos_1057` passes static hygiene, kernel/axiom verification (`[propext, Classical.choice, Quot.sound]`), forensic warning alignment, and `rfl` statement bridging; the computational sanity check reproduces OEIS A006931 up to `10^6` cleanly; and all citations, prior-art disclosures, and AI disclosures are verified and honest.

OPEN_OBJECTIONS: 0
VERDICT: PASS
