# Gate 1 — Literature & Statement Fidelity Audit for Erdős Problem #1013

## 1. Exact Problem Statement & Formalization Fidelity

### Upstream Natural-Language Statement (`erdosproblems.com/1013` / Erdős 1971)
Let $h_3(k)$ be the minimal number of vertices $n$ such that there exists a triangle-free graph on $n$ vertices with chromatic number $k$.
1. Find an asymptotic formula for $h_3(k)$ as $k \to \infty$.
2. Prove that
   $$\lim_{k \to \infty} \frac{h_3(k + 1)}{h_3(k)} = 1.$$

### Pinned Formal Conjectures Statement (`FormalConjectures/ErdosProblems/1013.lean`, commit `9097e2f9`)
Directly inspected lines 1–118 of `/root/lts-lean/formal-conjectures/FormalConjectures/ErdosProblems/1013.lean`:
- Definition (lines 44–45):
  ```lean
  noncomputable def h3 (k : ℕ) : ℕ :=
    sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}
  ```
- Open conjectures:
  - `Erdos1013.erdos_1013.parts.i`: `(fun k ↦ (h3 k : ℝ)) ~[atTop] erdos_1013.parts.i.answer`
  - `Erdos1013.erdos_1013.parts.ii`: `Tendsto (fun k : ℕ ↦ (h3 (k + 1) : ℝ) / h3 k) atTop (nhds 1)`
- Solved/known variants declared in the same file:
  - `Erdos1013.erdos_1013.variants.graver_yackel` (lines 90–93):
    ```lean
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (Real.log k / Real.log (Real.log k)) * k ^ 2 ≤ (h3 k : ℝ)
    ```
  - `Erdos1013.erdos_1013.variants.lower` (lines 101–104):
    `∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (1 / 2 - ε) * k ^ 2 * Real.log k ≤ (h3 k : ℝ)`
  - `Erdos1013.erdos_1013.variants.upper` (lines 113–116):
    `∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (h3 k : ℝ) ≤ (2 + ε) * k ^ 2 * Real.log k`

### Loophole & Fidelity Audit
- **Nonemptiness of `sInf`:** Because `Nat.sInf ∅ = 0`, any formal proof about `h3 k` must ensure the defining set is nonempty; our `Erdos1013.lean` explicitly proves `exists_triangleFree_chromaticNumber_eq` for all `k : ℕ` via Mycielski's construction (`h3_set_nonempty`).
- **Degenerate `k = 0`:** `G = ⊥` on `Fin 0` is triangle-free with `chromaticNumber = 0`, giving `h3 0 = 0` (also proved explicitly in `h3_zero`).
- **No `ℕ` subtraction or quantifier loopholes:** `CliqueFree 3` matches triangle-freeness (`triangleFree_iff` proved), and `G.chromaticNumber = k` uses `ℕ∞` coercion without truncation.
- **Scope honesty:** The main open questions (`parts.i` and `parts.ii`) remain **OPEN**. Our submission is strictly a **`PARTIAL`** result (original from-scratch Lean 4 formalization of `erdos_1013.variants.graver_yackel`, Shearer's 1983 independence bound, the stronger `(1/4 - ε) k^2 log k` asymptotic lower bound, exact small values, and a sharper Ramsey-bootstrapped finite lower-bound table for $k = 7\dots 12$).

## 2. Live Status & Crowding Check (`erdosproblemaday.com` & `erdosproblems.com`)

Directly checked on 2027-01-02:
- `erdosproblemaday.com/problem/1013`: status **OPEN**; no `SOLVED` or `VERIFIED` solution exists.
- `erdosproblemaday.com/report/1013` (working report, July 29, 2026): summarizes known finite bounds including $33 \le h_3(6) \le 40$ (combining Goedgebeur 2020 Claim 8 with Abrishami–Erfanian 2023) and asymptotic bounds $(1/2 - o(1)) k^2 \log k \le h_3(k) \le (2 + o(1)) k^2 \log k$.
- `erdosproblemaday.com/submission/n2vb8b` (sole community submission, jartox11, 21 Dec 2026): proves a degree-structure constraint on hypothetical triangle-free $k$-chromatic graphs with $n \le 42$; does not alter finite lower bounds on $h_3(k)$ or provide a Lean 4 formalization.
- No prior Lean 4 formalization of `Erdos1013.erdos_1013.variants.graver_yackel`, Shearer's 1983 theorem for `Erdos1013.h3`, or `h3_ramsey_table` exists in `formal-conjectures` or on `erdosproblemaday.com`.

## 3. Verified Primary References (All Opened & Checked)

1. **P. Erdős** (1971), *Some unsolved problems in graph theory and combinatorial analysis*, Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969), 97–109. (Cited in pinned `1013.lean`.)
2. **J. E. Graver and J. Yackel** (1968), *Some graph theoretic results associated with Ramsey's theorem*, J. Combinatorial Theory 4, 125–175. Proved $h_3(k) \gg \frac{\log k}{\log \log k} k^2$. (Cited in pinned `1013.lean`.)
3. **J. B. Shearer** (1983), *A note on the independence number of triangle-free graphs*, Discrete Mathematics 46(1), 83–87. Proved $\alpha(G) \ge n f(d)$ where $f(x) = (x \ln x - x + 1)/(x - 1)^2$ for triangle-free graphs on $n$ vertices of average degree $d$.
4. **J. Goedgebeur and S. P. Radziszowski** (2013), *New Computational Upper Bounds for Ramsey Numbers $R(3, k)$*, Electronic J. Combinatorics 20(1) #P30, `arXiv:1210.5826v4` (directly opened and checked). Records the verified upper bounds used as explicit hypotheses in `h3_ramsey_table`:
   - $R(3, 8) = 28$ (McKay–Min 1992),
   - $R(3, 9) = 36$ (Grinstead–Roberts 1982),
   - $R(3, 10) \le 42$, $R(3, 11) \le 50$, $R(3, 12) \le 59$ (Lesser), $R(3, 13) \le 68$, $R(3, 14) \le 77$, $R(3, 15) \le 87$, $R(3, 16) \le 98$.
5. **J. Goedgebeur** (2020), *On minimal triangle-free 6-chromatic graphs*, J. Graph Theory 93(1), 34–48, `arXiv:1707.07581v3` (directly opened and checked). Established $32 \le h_3(6) \le 40$, $h_3(7) \ge 41$, complete enumeration of $(5, n)$-graphs for $n = 22\dots 24$ (all having $\Delta \ge 7$), and **Claim 8**: any hypothetical $(6, 32)$-graph must have maximum degree $\Delta(G) = 6$ (and any hypothetical $(6, 33)$-graph must have $\Delta(G) \in \{6, 7\}$; removing a degree-6 vertex and its neighborhood from an mtf $(6, 32)$-graph leaves a $(5, 25)$-graph with $\Delta \le 5$). Also cites **T. R. Jensen and G. F. Royle** (1995), *Small graphs with chromatic number 5: a computer search*, J. Graph Theory 19, 107–116, who established $h_3(5) = 22$.
6. **G. Exoo and J. Goedgebeur** (2019), *Bounds for the smallest $k$-chromatic graphs of given girth*, Discrete Mathematics & Theoretical Computer Science 21(3) #17, `arXiv:1805.06713v4` (directly opened and checked). Table 1 records $n_4(6) \ge 32$, $n_4(7) \ge 41$, $n_4(8) \ge 51$, and Lemma 1 establishes the Kostochka-based recurrence $n_4(k) \ge n_4(k-1) + \max(k, \lceil 3(k-2)/2 \rceil) + 1$, whose iteration from $n_4(8) \ge 51$ yields the baseline lower bounds $n_4(9) \ge 63$, $n_4(10) \ge 76$, $n_4(11) \ge 91$, $n_4(12) \ge 107$.
7. **E. Davies and F. Illingworth** (2022), *The $\chi$-Ramsey problem for triangle-free graphs*, SIAM J. Discrete Math. 36(2), 1124–1134, `arXiv:2107.12288` (directly opened and checked). Proved $\chi(G) \le (2 + o(1))\sqrt{n / \log n}$ for triangle-free $G$, giving $h_3(k) \ge (1/2 - o(1)) k^2 \log k$.
8. **Z. Hefty, P. Horn, D. King, and F. Pfender** (2025), *Improving $R(3, k)$ in just two bites*, `arXiv:2510.19718` (cited in pinned `1013.lean`). Gives the best-known upper bound $h_3(k) \le (2 + o(1)) k^2 \log k$ (as noted in `1013.lean`).
9. **G. Abrishami and A. Erfanian** (2023), *A note on Reed's conjecture for triangle-free graphs*, Discrete Mathematics 346, 113609 (Theorem 3: Reed's bound $\chi(G) \le \lceil (\Delta(G) + \omega(G) + 1)/2 \rceil$ holds for every triangle-free graph on at most 32 vertices with $\chi(G) \ne 5$) / EPD Report #1013 (July 29, 2026): combined with Goedgebeur (2020) Claim 8 ($\Delta(G) = 6$, $\omega(G) = 2$ for any hypothetical $(6, 32)$-graph $G$), this yields $6 = \chi(G) \le \lceil (6+2+1)/2 \rceil = 5$, a contradiction, proving $h_3(6) \ge 33$. Used explicitly as a hypothesis `(h6 : 33 ≤ Erdos1013.h3 6)` in our conditional theorem `h3_ramsey_table`, never asserted as an axiom.

## 4. Gate 1 Decision

Erdős #1013 is genuinely open, faithfully formalized in `FormalConjectures/ErdosProblems/1013.lean`, lightly trafficked on EPD, and admits a **100% original, from-scratch** partial contribution combining:
- a full Lean 4 kernel-verified formalization of Shearer's 1983 independence bound, the unconditional $(1/4 - \varepsilon) k^2 \log k$ asymptotic lower bound, exact small values, Mycielski nonemptiness/upper recurrence, and the exact upstream theorem `Erdos1013.erdos_1013.variants.graver_yackel`;
- a formally proved Ramsey-bootstrap lower-bound theorem (`h3_ramsey_table`) strictly improving the Exoo–Goedgebeur (2019) Table 1 ($k = 7, 8$) and Lemma 1 Kostochka-recurrence ($k = 9\dots 12$) baseline ($43, 54, 66, 80, 95, 111$ vs $41, 51, 63, 76, 91, 107$); and
- independent computational verification of all bounds plus independently generated $(5, 22)$ and $(5, 25)$ labeled witnesses.

GATE1_DECISION: PROCEED
