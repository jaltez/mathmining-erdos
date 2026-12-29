# Research Log & AND-OR Blueprint — Erdős #709

## Goal
Strictly improve the best known upper bound on Erdős Problem #709 ($f(n) \le 7 \lceil n^{3/7} \rceil$, exponent $3/7 \approx 0.428571$) via a general formal bridge from finite-slope Arithmetic Kakeya (`HasSD`) to `Erdos709.f`, yielding:
1. **Formal Arithmetic Kakeya bridge (Lean 4, zero `sorry`)** `[a: elementary-rigorous]`:
   `erdos_709_f_le_of_SD` and `erdos_709_isBigO_of_SD`: any nonempty finite rational slope set `R : Finset ℚ` satisfying `HasSD R β C` ($\beta > 1, C > 0$) implies
   $$f(n) \le L(R) \cdot \left\lceil C^{1/\beta}\, n^{1 - 1/\beta} \right\rceil \quad (\forall n \ge 1), \qquad f(n) = O\!\left(n^{1 - 1/\beta}\right).$$
2. **Explicit non-asymptotic all-$n$ theorem (Lean 4, zero `sorry`)** `[a: elementary-rigorous]`:
   `erdos_709_five_twelfths`: using the 8 integer slopes $R_2 = \{-9,-5,-3,-2,-1,0,1,3\}$ ($Q = 1, L = 13, \beta = 12/7, C = 2^{25/7}$),
   $$f(n) \le 13 \cdot \left\lceil 2^{25/12} \cdot n^{5/12} \right\rceil \qquad (\forall n \ge 1, \quad 5/12 \approx 0.416667 < 3/7).$$
3. **Self-contained iterated asymptotic theorem (Lean 4, zero `sorry`)** `[a: elementary-rigorous]`:
   `erdos_709_sqrt2_minus_one`: iterating the self-contained Katz–Tao step (`hasSD_step`),
   $$\forall \varepsilon > 0, \qquad f(n) = O_\varepsilon\!\left(n^{\sqrt{2} - 1 + \varepsilon}\right) \qquad (\sqrt{2} - 1 \approx 0.414214 < 3/7).$$
4. **Katz–Tao (2002) Theorem 4.2 & Arithmetic Kakeya Conjecture corollaries**:
   - Via $\Phi(a, b) = (a + b, a) \in \mathrm{GL}_2(\mathbb{Q})$, proper rational slopes $r \in (\mathbb{Q} \cup \{\infty\}) \setminus \{-1\}$ map bijectively to finite rational slopes $\tilde{r} = \frac{1}{1+r} \in \mathbb{Q}$ ($\tilde{\infty} = 0$) and $\pi_{-1} \circ \Phi = \pi_\infty$. Combining our Lean-verified bridge with Katz–Tao (2002, Theorem 4.2, `arXiv:math/0102135v1`, noting its generic fractional-linear construction from $T_0 = \{(0,1,2)\}$ yields rational slopes) `[b: modulo-cited]`:
     $$f(n) = O_\varepsilon\!\left(n^{1 - 1/\alpha + \varepsilon}\right) = O_\varepsilon\!\left(n^{0.40303172 + \varepsilon}\right)$$
     where $\alpha \approx 1.67513087$ is the unique root in $(1, 2)$ of $\alpha^3 - 4\alpha + 2 = 0$.
   - Conditional corollary `[a: elementary-rigorous]`: the Arithmetic Kakeya Conjecture over $\mathbb{Q}$ ($\forall \varepsilon > 0, \exists R\ C,\; R.\mathrm{Nonempty} \land \mathrm{HasSD}\ R\ (1+\varepsilon)\ C$) implies $f(n) = O_\varepsilon(n^\varepsilon)$ for every $\varepsilon > 0$.

## AND-OR Blueprint (All Nodes Verified in Lean 4)
- [x] **Root A (`erdos_709_five_twelfths`)** `[a: elementary-rigorous]` — Lean 4 verified in `lean/Erdos709Upper.lean`
  - [x] **L1 (`hasDistinctMultiples_of_hall`)**: Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) implies `Erdos709.HasDistinctMultiples A start length` from `∀ S ⊆ A, S.card ≤ (divNbr start length S).card`.
  - [x] **L2 (`firstMult_add_mul_mem_divNbr`)**: For `d ∈ S` (`0 < d ≤ M`), `firstMult start d + j * d ∈ divNbr start (L * M) S` for all `j < L`.
  - [x] **L3 (`one_block_of_SD`)**: Clearing denominators of `R : Finset ℚ` (`Q = commonDen R`, span `L = slopeSpan R hR`), the embedding `d ↦ (firstMult start d - zmin * d, Q * d)` satisfies `(|S| : ℝ) ≤ C * (|divNbr start (L * M) S| : ℝ) ^ β`.
  - [x] **L4 (`erdos_709_admissible_of_SD`, `erdos_709_f_le_of_SD`, `erdos_709_isBigO_of_SD`)**: Disjoint-block aggregation over `k` consecutive `L * M`-blocks + `L1` gives `Erdos709.IsAdmissible n (k * L)` and `Erdos709.f n ≤ L * ⌈C^(1/β) * n^(1 - 1/β)⌉` for all `n ≥ 1`.
  - [x] **L5 (`hasSD_base`)**: `HasSD {0, 1} 2 1`.
  - [x] **L6 (`hasSD_step`)**: Self-contained Katz–Tao Lemma 3.4 / Corollary 3.5 step with explicit rational dual slope `dualSlope r0 rstar s r = r0 + (r - r0) / (s * (r - rstar))` and exact pure-`ℕ` iterated-popularity constant:
    `HasSD R₀ β C₀ → HasSD (R₀ ∪ {r0, rstar} ∪ R₀.image (dualSlope r0 rstar s)) ((4*β - 1)/(2*β)) ((C₀ * 2^(R₀.card * (β + 1)))^(1/(2*β)))`.
  - [x] **L7 (`hasSD_step1`, `hasSD_step2`, `erdos_709_five_twelfths`, `erdos_709_isBigO_five_twelfths`)**: Instantiating `L6` twice (`R₀ = {0,1}` → `R₁ = {-3,-1,0,1}` with `(r0,r*,s)=(-3,-1,1)` → `R₂ = {-9,-5,-3,-2,-1,0,1,3}` with `(r0,r*,s)=(-5,-2,2⁻¹)`) gives `HasSD R₂ (12/7) (2^(25/7))` with `commonDen R₂ = 1`, `slopeSpan R₂ = 13`, hence `Erdos709.f n ≤ 13 * ⌈2^(25/12) * n^(5/12)⌉`.
- [x] **Root B (`erdos_709_sqrt2_minus_one`)** `[a: elementary-rigorous]` — Lean 4 verified in `lean/Erdos709Upper.lean`
  - [x] **L8 (`betaSeq_gt_limit`, `betaSeq_gap`)**: `betaSeq 0 = 2`, `betaSeq (k+1) = (4 * betaSeq k - 1) / (2 * betaSeq k)` satisfies `1 + √2/2 < betaSeq k ≤ 1 + √2/2 + (1/2)^k`.
  - [x] **L9 (`exists_hasSD_betaSeq`)**: Induction on `k` using `L5` + `L6` (picking `r0 = max(R₀) + 1`, `rstar = max(R₀) + 2`, `s = 1`) proves `∀ k, ∃ R C, R.Nonempty ∧ HasSD R (betaSeq k) C`.
  - [x] **L10 (`erdos_709_sqrt2_minus_one`)**: Combine `L4`, `L8`, `L9` to prove `∀ ε > 0, Erdos709.f =O[atTop] (fun n => (n : ℝ) ^ (Real.sqrt 2 - 1 + ε))`.

## Computational & Mechanical Verification Findings
- **Lean 4 kernel verification (`tools/check_lean.sh`)**:
  - Compiled `lean/Erdos709Upper.lean` cleanly against `FormalConjectures.ErdosProblems.«709»` (Lean `v4.33.1`).
  - `verify/lean_report.json`: `verdict: "accepted"`, zero `sorry`, zero `native_decide`, zero custom axioms; `#print axioms Erdos709Upper.erdos_709_sqrt2_minus_one` returned `[propext, Classical.choice, Quot.sound]`.
- **Independent Python checker (`verify/check.py`)** `[d: computational]`:
  - `--self-test` passed 2 positive controls and 3 negative controls (corrupted dual slope, impossible `{2,3}` length-3 matching, false `SD` exponent all rejected).
  - `--verify` independently verified exact rational arithmetic for $R_1, R_2$, the 5-step exact recursion constants, 42 Hopcroft–Karp exact matching instances, and 96 finite-set `HasSD` stress checks (`verify/report.json`: `verdict: "accepted"`).

## Dead Ends & Refuted Ideas
- Direct Szemerédi–Trotter on $\mathcal{P} = [L] \times B$ and lines $y = p_d + d x$ only yields $R \ge c \sqrt{m L}$, failing to beat $O(n^{1/2})$ because Szemerédi–Trotter allows parallel lines of repeated slopes $d$.
- Pure $q$-fold or $r$-fold Hölder generalizations of the 2-step 4-projection lemma give exponents $(4q-1)/(2q)$ and $(4r-1)/(2r)$, which worsen from $7/4$ toward $2$ as $q, r \ge 3$; the genuine gain comes from Katz–Tao's iterated popularity refinement (Lemma 3.4 / Corollary 3.5).

## Current Status
VERIFIED_PARTIAL: All Lean 4 proofs and independent computational checks accepted; ready for blind cross-family adversarial reviews (Gate 4) and Gate 5 dry-run.
