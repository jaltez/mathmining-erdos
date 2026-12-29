# Literature & Fidelity Audit — Erdős #709

- **Catalog status (at start)**: `open` (updated `2025-08-31` in `teorth/erdosproblems`)
- **2026 Registry Audit**:
  - `erdosproblems.ai`: `0` 2026 claims
  - `palomar-registry.org`: `0` entries
  - `erdosproblemaday.com`: `OPEN` (working report July 27, 2026 + 3 reader partial submissions Dec 21–26, 2026)
  - `vygr` live search (arXiv / Zenodo / Hexagon / Conjectures.io): `CLEAN_2026` (no proof settling asymptotic order, no upper bound beating $O(n^{3/7})$)
- **Prize**: `$0`
- **Tags**: number theory
- **FormalConjectures file**: `lean/UPSTREAM_709.lean` (`FormalConjectures/ErdosProblems/709.lean`)
- **Static Lean loophole hints**: none

## Exact Statement
For every finite $A \subset [2, \infty) \cap \mathbb{N}$ of size $|A| = n$, let $M = \max(A)$.
- `HasDistinctMultiples A start length`: there exists an injective map `choice : ℕ → ℕ` on `A` such that for all `a ∈ A`, `choice a ∈ Finset.Icc (start + 1) (start + length)` and `a ∣ choice a`.
- `IsAdmissible n c`: for every `A : Finset ℕ` with `A.card = n` and `∀ a ∈ A, 2 ≤ a`, and every `start length : ℕ` with `c * (A.sup id : ℝ) ≤ length`, `HasDistinctMultiples A start length` holds.
- `f n = sInf {c : ℝ | IsAdmissible n c}`.
- Main open question (`erdos_709`): determine the asymptotic order of magnitude of `f n`.

## Statement Fidelity & Loophole Audit
- Checked `lean/UPSTREAM_709.lean` line-by-line:
  - For $n \ge 1$, the set `{c : ℝ | IsAdmissible n c}` contains `n` (trivial greedy / disjoint $M$-blocks) and is bounded below by `0`, so `sInf` is a true infimum (no `sInf ∅ = 0` loophole).
  - Note: for any `c : ℝ`, proving `IsAdmissible n c` IMMEDIATELY yields `f n ≤ c` via `csInf_le` (since `{c | IsAdmissible n c}` is bounded below by `0`, as `length = 0` fails for `n ≥ 1` and `c < 0` would allow `length = 0`).
  - Zero formalization loopholes detected.

## Opened & Verified Primary Literature
1. **Erdős & Surányi (1959)**, *Bemerkungen zu einer Aufgabe eines mathematischen Wettbewerbs*, Mat. Lapok 10, 39–48 (cited in `UPSTREAM_709.lean` and `erdosproblemaday.com/report/709`):
   - Proved $(\log n)^c \ll f(n) \ll n^{1/2}$.
2. **W. van Doorn (2026)**, *On the length of an interval that contains distinct multiples of the first $n$ positive integers*, `arXiv:2601.16972` / Integers (2026) #A7 (opened via `vygr`):
   - Improved lower bound to $\frac{\log n}{\log\log n} \ll f(n)$.
3. **W. van Doorn, Y. Li, Q. Tang (2026)**, *Optimal bounds for an Erdős problem on matching integers to distinct multiples*, `arXiv:2603.28636` (opened via `vygr`):
   - Solves Erdős #650 (matching size $\min(m, \lceil 2\sqrt{m}\rceil)$ in length $2 a_m$) and gives small-$n$ lower bound $f(n) \ge 3$ for $n \ge 6$.
4. **S. D. Kominers (2026)**, *Long Intervals Without Distinct Multiples of the First $n$ Positive Integers*, `arXiv:2607.10431v1` (cited and transferred in `erdosproblemaday.com/report/709`):
   - Gives $\liminf f(n)/\log n \ge 1/e$.
5. **Star Fleet Math (July 14, 2026) & `erdosproblemaday.com/report/709` (July 27, 2026)** (opened in full):
   - Best currently known upper bound on #709: $f(n) \le 7 \lceil n^{3/7} \rceil \le 14 n^{3/7}$ (exponent $3/7 \approx 0.428571$), via the 4-projection lemma $|G|^4 \le R^7$ (Bourgain–Katz–Tao 1999).
6. **Reader partial submissions on `erdosproblemaday.com/problem/709`** (opened all 3):
   - `n3ne63` (Iván Fuentes, Dec 21, 2026, `PARTIAL`): $f(n) = 3$ for $6 \le n \le 14$.
   - `5vnp72` (Juan Beltran, Dec 25, 2026, `VERIFIED`): explicit lower thresholds $f(n) \ge 4,5,6,7,8$ for $n \ge 17, 54, 190, 844, 3654$.
   - `ajha63` (Nicolas Fernando Martini, Dec 26, 2026, `PARTIAL`): $f(15) = f(16) = 3$.
7. **N. H. Katz & T. Tao (2001/2002)**, *New bounds for Kakeya problems*, J. Anal. Math. 87 (2002), 231–263, `arXiv:math/0102135v1` (opened in full HTML):
   - Section 3, Lemma 3.4 & Corollary 3.5: elementary iterated popularity recursion $\mathrm{SD}(\beta) \implies \mathrm{SD}((4\beta-1)/(2\beta)) \downarrow 1 + \sqrt{2}/2 \approx 1.707107$.
   - Section 4, Theorem 4.1 & 4.2: advanced iteration $\mathrm{SD}(\alpha)$ for $\alpha \approx 1.67513087$, largest root of $\alpha^3 - 4\alpha + 2 = 0$.
8. **B. Green & I. Z. Ruzsa (2018/2019)**, *On the arithmetic Kakeya conjecture of Katz and Tao*, Period. Math. Hungar. 78, 135–151, `PMC6528801` (opened in full):
   - Theorem 1.6 proves equivalence of the finite-slope sum-difference conjecture with Erdős–Selfridge's prime-multiples interval problem (Conjecture 1.5).
9. **T. Tao (2025)**, *Sum-difference exponents for boundedly many slopes, and rational complexity*, `arXiv:2511.15135v1` (opened in full HTML):
   - Confirms best published upper bound on the sum-difference infimum is $\alpha \approx 1.67513...$, and records projective invariance of $\mathrm{SD}(R; s)$.

## Novelty Assessment
No published paper or submission applies iterated Arithmetic Kakeya / Katz–Tao sum-difference exponents beyond the 4-projection `3/7` bound to Erdős Problem #709, nor formalizes the general bridge `SD(R, β, C) → f_{709}(n) = O(n^{1 - 1/β})` and the iterated Corollary 3.5 recursion (`f_{709}(n) = O_ε(n^{\sqrt{2}-1+\varepsilon})` and explicit `O(n^{5/12})`) in Lean 4 against `FormalConjectures.ErdosProblems.709`.

## Gate 1 Decision
GATE1_DECISION: PROCEED
