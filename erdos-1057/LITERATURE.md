# Literature & Statement Fidelity Audit — Erdős Problem #1057

## 1. Exact Problem Statement & Formalization Fidelity

**Informal statement** ([erdosproblems.com/1057](https://www.erdosproblems.com/1057), Guy Problem A13):
Let $C(x)$ count the number of Carmichael numbers in $[1, x]$. Is it true that
$$C(x) = x^{1 - o(1)},$$
i.e., $\lim_{x \to \infty} \frac{\log C(x)}{\log x} = 1$?

**Pinned Formal Conjectures statement** (`FormalConjectures/ErdosProblems/1057.lean`, commit `9097e2f9`, archived verbatim in `lean/UPSTREAM_1057.lean`; `FormalConjecturesForMathlib/NumberTheory/Carmichael.lean`, commit `9097e2f9`, archived verbatim in `lean/UPSTREAM_Carmichael.lean`):
```lean
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

theorem erdos_1057 :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) := by
  sorry
```

**Loophole & fidelity audit:**
1. **`IsCarmichael` fidelity:** `Nat.FermatPsp n b` in Mathlib requires `b ^ (n - 1) ≡ 1 [MOD n] ∧ ¬ n.Prime ∧ 1 < n`. Requiring this for all `b ≥ 1` with `n.Coprime b` excludes `0`, `1`, and all primes, and matches the standard definition of a Carmichael number (equivalently characterized by Korselt's criterion: composite, squarefree, `> 1`, and `p - 1 ∣ n - 1` for every prime `p ∣ n`).
2. **`Set.ncard` finiteness check:** For every real `x`, `{n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}` is bounded above by `⌊x⌋₊` (or empty if `x < 0`), hence always finite. There is no `ncard` of an infinite set collapsing to `0`.
3. **Interval `[1, x]` vs `n : ℕ`:** Since `IsCarmichael 0` is false (`1 < n` fails), `{n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}` is literally the set of Carmichael numbers in `[1, x]`.
4. **`Real.log 0 = 0` check:** Because the limit is taken `atTop` (`x → ∞`) and `C(x) ≥ 1` for `x ≥ 561`, `Real.log (carmichaelCounting x)` is eventually evaluated on positive values `≥ 1` and `Real.log x > 0`. No `0 / 0` or `log 0 = 0` loophole affects the `atTop` limit.
5. **Exact comparison with `JENW1N/erdos1057-lean` baseline:** `FormalConjecturesForMathlib/NumberTheory/Carmichael.lean` is byte-for-byte identical between `erdos1057-lean`'s baseline and pinned Formal Conjectures `9097e2f9`. In `1057.lean`, `carmichaelCounting` is identical; the only change in `erdos_1057` between the older Conjectures.io baseline and `9097e2f9` is that the older file wrapped the target in `answer(sorry) ↔ ...` (resolved to `True ↔ ...` under `-Dweak.google.answer=always_true`), whereas `9097e2f9` states the clean affirmative proposition directly. Our adapted endpoint `Erdos1057.erdos_1057_solution := Bounty.target.mp True.intro` proves the exact clean `9097e2f9` statement without any `True ↔` wrapper.

## 2. Live Status, Novelty & Prior Art Audit (checked 2027-01-02)

- **Erdős Problem a Day** (`https://erdosproblemaday.com/problem/1057`):
  - Status chip: `OPEN` (community database updated `2025-09-28`).
  - Reader submissions: **0** (`mm_submissions_total = 0`).
  - Site working report (`2026-07-29`): `PARTIAL` (exact count $C(10^9) = 646$; asymptotic problem reported open).
  - No `SOLVED`/`VERIFIED` submission and no blocking closure notice.
- **Local catalog** (`data/catalog.json`): `status: "open"`, `is_truly_open: true`, `palomar_entries: []`, `ai_claims_2026: ["2026_10_10_jenw1n"]`.
- **Formal Conjectures** (`9097e2f9`): `erdos_1057` still has `sorry` and `@[category research open, question, AMS 11]`.

## 3. Verified Literature & Prior Complete Proofs

All cited entries below were opened and verified on 2027-01-02 via arXiv API, GitHub API, and local repository inspection:

1. **Classical upper and lower bounds (referenced in `1057.lean`):**
   - **[Er56c]** P. Erdős, *On pseudoprimes and Carmichael numbers*, Publ. Math. Debrecen (1956), 201–206: upper bound $C(x) < x \exp(-c \frac{\log x \log\log\log x}{\log\log x})$ and conjecture $C(x) = x^{1-o(1)}$.
   - **[Po89]** C. Pomerance, *Two methods in elementary analytic number theory* (1989), 135–161: heuristic $C(x) = x \exp(-(1+o(1)) \frac{\log x \log\log\log x}{\log\log x})$.
   - **[AGP94]** W. R. Alford, A. Granville, C. Pomerance, *There are infinitely many Carmichael numbers*, Ann. of Math. (2) 139 (1994), 703–722: proved $C(x) > x^{2/7}$ for large $x$.
   - **[Ha08]** G. Harman, *Watt's mean value theorem and Carmichael numbers*, Int. J. Number Theory 4 (2008), 241–248: improved exponent to $0.33336704$.
   - **[Li22]** J. D. Lichtman, *Primes in arithmetic progressions to large moduli, and shifted primes without large prime factors*, `arXiv:2211.09641v1` (2022-11-14, verified via arXiv API): improved exponent to $0.3389$.
2. **First full proof & Lean 4 formalization (prior work integrated and verified here):**
   - **J. Kohlmeyer, L. Kruer, W. Howe, and G. Huffman** (`JENW1N/erdos1057-lean`, commit `fd7bc2cac0e0518406be9eb6f07b29cb5239b0e3`; Justin Sun Prize PR `TheJustinSunPrize/awards#4874`, opened `2026-10-08`, updated `2026-10-10`, state `open`, `merged: False`): complete unconditional proof of $\lim_{x\to\infty} \log C(x)/\log x = 1$, with Lean 4 formalization by J. Kohlmeyer and L. Kruer (using OpenAI Codex and OpenAI's Lean Dirichlet $L$-function development `OAI.NumberTheory.DirichletL...`). Includes the 320-module October 8 proof and the October 9 single-file standalone revision `standalone/Challenge.lean` (17,716,380 bytes, SHA-256 `20df80a9cba8503fe6cfceeccc6de2e7b7db94beb0532eed064ca1e2a65ff667`).
3. **Independent second proof on arXiv (verified via arXiv API):**
   - **Andrew Granville with Claude**, *The number of Carmichael numbers up to $x$*, `arXiv:2612.25606v2` (submitted `2026-12-15`, updated `2026-12-18`): gives a second proof of Erdős's conjecture $C(x) = x^{1-o(1)}$ explicitly citing the Lean proof of Kohlmeyer–Kruer–Howe–Huffman (`[KKHH]`), and shows Pomerance's finer conjecture follows from a good lower bound on shifted primes $p$ with smooth $p-1$.
4. **Other recent arXiv papers on Carmichael numbers (checked 2026-09 to 2026-11):**
   - Grantham–Shallue–Webster (`arXiv:2611.33446v1`), Webster–Webster (`arXiv:2611.21013v1`), Gupta–Webster–Webster (`arXiv:2610.02550v1`), Randrianantenaina–Uncu (`arXiv:2611.24275v1`), Bensella (`arXiv:2611.02054v1`, `2610.26065v1`, `2610.24042v1`): specialized families/computations; none supersedes the formal Lean resolution.

## 4. Attribution & Contribution Scope

- **No original mathematical discovery is claimed.** All mathematics and Lean proof tactics are prior work of **Jensen Kohlmeyer, Liam Kruer, Will Howe, and Grant Huffman** (with OpenAI Codex and OpenAI analytic Dirichlet $L$-function formalization).
- **This bundle's contribution:** independent standalone Lean 4 kernel & axiom verification of the complete proof with `TaskSupport` removed and exact endpoint matching pinned `FormalConjectures` `9097e2f9`, exact finite Carmichael sanity verification, literature/novelty audit (including `arXiv:2612.25606v2`), mathematical digest, blind cross-family adversarial reviews, and public archival for Erdős Problem a Day.

GATE1_DECISION: PROCEED
