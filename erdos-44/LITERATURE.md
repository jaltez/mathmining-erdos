# Gate 1 Literature & Statement Audit — Erdős Problem #44

**Target:** Erdős Problem #44 (Erdős, [Er84b, p.16], [Er91], [Er95], [Er97c]; Guy, *Unsolved Problems* C9)
**Date:** 2027-01-01
GATE1_DECISION: PROCEED
Claim type: partial

---

## 1. Exact problem statement & formalization fidelity

### Original statement (`erdosproblems.com/44`, last edited 2026-01-09)
> Let $N \ge 1$ and $A \subset \{1,\ldots,N\}$ be a Sidon set. Is it true that, for any $\epsilon>0$, there exist $M$ and $B \subset \{N+1,\ldots,M\}$ (which may depend on $N,A,\epsilon$) such that $A\cup B \subset \{1,\ldots,M\}$ is a Sidon set of size at least $(1-\epsilon)M^{1/2}$?

Related: #329, #707 (a positive solution to #707 implies this, which implies #329).

### Upstream Lean 4 statement (`FormalConjectures/ErdosProblems/44.lean` @ `9097e2f9`, `Erdos44.erdos_44`)
```lean
theorem erdos_44 : ∀ᵉ (N ≥ (1 : ℕ)) (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) →
    ∀ᵉ (ε > (0 : ℝ)), ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
      IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card := by
  sorry
```
(`∀ᵉ`/`∃ᵉ` are Batteries `ExtendedBinder` shorthands for iterated `∀ x, hyp → …` / `∃ x, hyp ∧ …`.)

### Loophole audit (no loophole found)
- **Quantifier order:** `∀ N ≥ 1, ∀ A ⊆ [1,N], IsSidon A, ∀ ε > 0, ∃ M > N, ∃ B ⊆ [N+1,M] …` — so `M` and `B` may depend on `N, A, ε`, exactly the intended corrected wording. (The erdosproblems.com page originally wrote "$M=M(\epsilon)$"; D. Sedov flagged this as a literal quantifier bug on 2026-01-09 and T. Bloom corrected the page to "(which may depend on $N,A,\epsilon$)". The League statement matches the corrected page; the remark "$M=M(\epsilon)$" survives only in the Lean docstring, not in the formal statement.)
- **Sidon definition:** `IsSidon` is `FormalConjecturesForMathlib.Combinatorics.Basic.IsSidon` over `Set ℕ`: distinct unordered pair sums `i₁ + i₂ = j₁ + j₂ ⇒ …` including doubles `i = j` (i.e. $B_2$ sets). This is the standard Sidon definition (distinct positive differences — equivalent). Note `A ⊆ Icc 1 N`, `B ⊆ Icc (N+1) M` are disjoint, so `(A ∪ B).card = A.card + B.card`.
- **Non-vacuity/non-triviality:** for fixed $N$ and $A$, as $\varepsilon\to 0$ the requirement is density $(1-o(1))\sqrt M$; since any Sidon set in $[1,M]$ has size $\le \sqrt M + O(M^{1/4})$ (cf. `maxSidonSubsetCard_icc_bound`: $\le 2\sqrt M$), the conclusion is not trivially achievable by taking $M$ small; and $M \le N$ is excluded by `∃ᵉ (M > N)`. No degenerate $n=0$ case ($N\ge1$, `A` any finite Sidon subset including empty).
- **Companion results in the same file:** `erdos_44.variants.empty_start` (the $A=\emptyset$ case, research-solved via Singer, related to #30), `example_sidon_set` (`{1,2,4,8,13}` is Sidon), `sidon_set_lower_bound`, `greedy_sidon_construction`.
- **Conclusion:** zero formalization loopholes detected; the formal statement faithfully matches the intended problem.

---

## 2. Live status and prior-art audit (all checked live 2027-01-01)

### Status: OPEN
- **erdosproblems.com/44:** 0 proof claims, 0 expositions, 6 forum comments; "Open database updated 2025-08-31".
- **erdosproblemaday.com/problem/44:** OPEN, **2 attempts**: (i) a LIVE site write-up (first posted 2026-07-25, updated with Rounds 2–6), (ii) a **PARTIAL** submission by Javi Lopez (2026-12-25, reviewed by one Claude Sonnet 5.6 referee seat, later updates reviewed by Claude Opus 5.5 seats).
- No solution or disproof in the literature: arXiv searches on 2027-01-01 (`Sidon` × {`extend`, `extending`, `extension`, `completion`, `complete`, `perfect difference set`, `prefix`}, 2025–2026) return no proof of #44. No `CLOSED` / verified `SOLVED` claim on EPD.

### References opened and verified (arXiv API + abs pages, 2027-01-01)
1. **[Si38]** J. Singer, *A theorem in finite projective geometry and some applications to number theory*, Trans. AMS 43 (1938) 377–385 — perfect difference sets of size $q+1$ in $\mathbb{Z}/(q^2+q+1)$; the classical near-optimal ($\sqrt M$) family. (Cited in the Lean file.)
2. **B. Alexeev, D. G. Mixon**, *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*, arXiv:2510.19804 (v1 2025-10-22, v2 2026-01-16; 15 pp., Lean reproducibility files) — resolves Erdős's \$1000 conjecture that every finite Sidon set extends to a finite perfect difference set *negatively*: $\{1,2,4,8,13\}$ is a counterexample. **Not a resolution of #44** (PDS extension is much stronger than near-optimal density).
3. **T. Niu**, *Size-4 Counterexamples to the Sidon-Extension Conjecture*, arXiv:2604.25214 — **withdrawn** (v3, 2026-05-14): $\{0,1,3,11\},\{0,1,4,11\}$ fail PDS extension, but P. Mueller's MathOverflow answer 501983 (Oct 2025) already proved the stronger result via W. Sawin's framework.
4. **W. Sawin**, MathOverflow answer 501983, *Can every Sidon set of size 3 be extended to a finite perfect difference set?* — affirmative for every large prime power $q$: Singer + Weil's Riemann Hypothesis for curves + primitive-root sieve (hence $|A|=3$ is covered for large prime powers, as the EPD write-up notes; keeps the caveat "unpublished / not human-refereed").
5. **S. Eberhard, F. Manners**, *The apparent structure of dense Sidon sets*, arXiv:2107.05744 (E-JC) — classification of dense Sidon sets coming from projective planes.
6. **K. O'Bryant**, *On the Thickness of Infinite Generalized Sidon Sets, I*, arXiv:2606.28651 (2026-06-26, v3 2026-07-26) — infinite generalized Sidon sets; notes Ruzsa's $n^{\sqrt2-1+o(1)}$ remains the record for infinite Sidon sets (EPD correction 2026-11-03).
7. **R. M. Roth, N. Raviv, I. Tamo**, *Construction of Sidon spaces with applications to coding*, arXiv:1705.04560 (2017) — Sidon spaces (product-unique subspaces of $\mathbb F_{q^n}$).
8. **J. Balogh, Z. Füredi, S. Roy**, *An upper bound on the size of Sidon sets*, arXiv:2103.15850 (2021) — $\le \sqrt n + 0.998\,n^{1/4}$.
9. **EPD live write-up** — https://erdosproblemaday.com/day/44-sidon-density-completion (2026-07-25 + rounds): structural negatives. The Singer "delete the collisions" template dies for seeds like $\{1,2,4,8,13\}$ (an external point forces $\Theta(q)$ integer collisions, one deletion repairs at most 4); the classical families (Singer, Bose–Chowla, Erdős–Turán, Spence–Ruzsa, Hughes–Cilleruelo) do not cover all finite Sidon sets (explicit 5- and 6-point obstruction sets $A_0=\{0,1,4,6,20\}$, $A_*=\{0,1,3,11,15\}$, $A_{**}=\{0,1,3,11,15,20\}$); Sidon spaces cannot give density one (binary critical regime; Castello et al. JAC 2023 emptiness criterion for monomial graphs). Cubic extensions of Bose–Chowla do not restore coverage. All numbers cited by the write-up are themselves reconstructed; the site flags several arithmetic slips.
10. **Javi Lopez**, EPD submission `x3657u` (2026-12-25, verdict PARTIAL; repo + companion paper + Lean files) — (1) every fixed Sidon prefix $A$ of size $k$ extends in $[1,M]$ for all large $M$ to a Sidon set of size $\ge c(k)\sqrt M$ with $c(k)>1/\sqrt2$ (for $k=4$: $25/24 - 5/(8e) \approx 0.81174$); (2) for prefix $\{1,2,5,7,21\}$ (translated) and a coset $D$ of size $q$ in $\mathbb{F}_{q^2}$, Sidon sets built on that coset lose $q^{1/2+\eta}$ marks against $\sqrt M$. Referee checked: the fixed-prefix averaging proof, the binary-subspace coset obstruction (most of the paper), the genus-one estimate (except two cited steps); **not** rebuilt: the Lean files; not checked: the explicit exponent of §4. Does **not** settle coefficient one.
11. **Forum thread** (`erdosproblems.com/forum/thread/44`): (a) umpolungfish (2026-07-12) posted a Singer-deletion proof; T. Bloom refuted it (*"does not rule out solutions such as $a-b_1=b_2-b_3$"*; *"the hard part of this problem seems to be to rule out solutions like $a-b_1=b_2-b_3$"*), noting one can delete $\ll N^{3/2}$ elements from a large Sidon set $B$ to kill collisions of shapes $a_1\pm a_2=b_1\pm b_2$ or $a_1\pm a_2=a_3\pm b$; (b) D. Sedov (2026-01-09) flagged the "$M=M(\epsilon)$" quantifier bug (page corrected by Bloom; formal statement unaffected).
12. **Context (no overlap):** arXiv:2605.03274 *Formalizing Singer Sidon Constructions and Sidon Set Infrastructure in Lean 4* (2026-05-12) — reusable Lean infrastructure for Singer sets and Sidon basics (opened; not used by this proof). Other keyword-search hits without verified identifiers are omitted.

### Known partial landscape (for Gate 2)
- $|A| \le 2$: density-one completions (elementary). $|A| = 3$: Sawin (unpublished, PDS embedding for large prime powers).
- $|A| = 4$: obstruction patterns fail PDS embedding (Mueller) but embed in Bose–Chowla rulers (EPD Round 2); $|A|\ge 4$ in general open (the Alexeev–Mixon seed $\{1,2,4,8,13\}$ doesn't embed in any PDS).
- Fixed-prefix quantitative gain $>1/\sqrt2$ (Javi Lopez, PARTIAL, Dec 2026).
- Deletion barriers for single-family repair; obstruction sets against the five Desarguesian families; Sidon-space obstruction (EPD write-up).

---

## 3. Gap assessment (Gate 2 preview, not a claim)
- **Open core:** arbitrary finite Sidon prefixes with unrestricted completion; no known construction or obstruction for general $A$; no finite residual (for fixed $A$, $M$ can be arbitrarily large).
- **Candidate verifiable fragments** (none in Lean today):
  1. a correct explicit lower bound $\exists$ completion with density $c\sqrt M$ (folklore baseline $c=1/\sqrt2$), and/or the fixed-prefix strict gain (Javi Lopez's methods);
  2. obstruction results of the EPD write-up (deletion barrier for perfect-difference-set repair; $A_0,A_*,A_{**}$ non-embedding certificates; binary critical Sidon-space emptiness);
  3. formal reductions to #707/#329 (positive #707 ⇒ #44 ⇒ #329).
- **Risk:** active work (site rounds; Javi Lopez's ongoing submissions and repos); however #44 has 0 confirmed solutions and only 2 tracked attempts. Any contribution must be positioned as a *partial / formal verification*, not a solution.
- **Statement fidelity & literature checks pass** ⇒ proceed to Gate 2 (computational search / feasibility of a Lean-formalizable partial).


---

## 4. Gate 4/5 verification addendum (2027-01-01)

- The target partial theorem (`(1/√2 − ε)√M ≤ |A ∪ B|`) has now been formalized and
  Lean-4-kernel verified in `lean/Erdos44.lean`
  (`Erdos44Quantitative.erdos_44_one_div_sqrt_two`); see `verify/lean_report.json`.
- Live status re-checked 2027-01-01 before submission: `erdosproblemaday.com/problem/44`
  OPEN (2 attempts, no verified solution), `erdosproblems.com/44` open, no new solution
  found; no collision with the partial claim (known partials are stronger only for fixed
  prefixes, e.g. Javi Lopez `x3657u` 2026-12-25; the folklore `1/√2` baseline is not a
  solution of #44).


---

## 5. Update 2027-01-01 (density one for `|A| ≤ 2`)

- The Lean file now also proves `erdos_44_density_one_of_card_le_two`: for every `N ≥ 1`,
  Sidon `A ⊆ [1,N]` with `|A| ≤ 2` and `ε > 0`, there are `M > N` and `B ⊆ [N+1,M]` with
  `A ∪ B` Sidon and `(1−ε)√M ≤ |A ∪ B|`.
- **Positioning (prior art):** the statement is known in the literature and is recorded in
  the live EPD #44 write-up (full density one is known for `|A| ≤ 2`; the general `|A|`
  problem remains open; fixed-prefix gains `> 1/√2` are Javi Lopez's 2026-12-25 PARTIAL).
  This update contributes the Lean 4 kernel verification, not new mathematics.
- **Live status check (2027-01-01):** `erdosproblemaday.com/problem/44` still OPEN (2 attempts,
  no verified solution); no competing Lean formalization of the `|A| ≤ 2` case found.
