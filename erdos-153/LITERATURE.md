# Gate 1 Literature & Statement Audit — Erdős Problem #153

**Target:** Erdős Problem #153 (Erdős–Sárközy–Sós 1994, Problem 2, p. 345)  
**Date:** 2026-12-31  
GATE1_DECISION: PROCEED

---

## 1. Exact Problem Statement & Formalization Fidelity

### Original statement (`[ESS94]`, Problem 2, p. 345)
Let $A \subset \mathbb{N}$ be a finite Sidon set of size $n$ (all unordered pair sums $a + b$ with $a \le b$, $a, b \in A$ are distinct), and write its sumset in increasing order as
$$A + A = \{s_1 < s_2 < \cdots < s_t\}, \qquad t = |A + A| = \binom{n+1}{2}.$$
Define the mean squared consecutive gap
$$Q(A) := \frac{1}{t} \sum_{i=1}^{t-1} (s_{i+1} - s_i)^2.$$
**Question:** Is it true that
$$f(n) := \min_{\substack{A \subset \mathbb{N},\ |A| = n \\ A\text{ Sidon}}} Q(A) \longrightarrow \infty \qquad \text{as } n \to \infty?$$

### Upstream Lean 4 statement (`google-deepmind/formal-conjectures`)
Verified verbatim from `FormalConjectures/ErdosProblems/153.lean`:
```lean
noncomputable def f (n : ℕ) : ℝ := ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)},
  let s := (A.1 + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 ((A.1 + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A.1 + A).card : ℝ)

theorem erdos_153 : Tendsto f atTop atTop := by sorry
```

### Formalization loophole audit
- **Translation invariance:** Shifting $A \mapsto A + c$ preserves Sidonicity, $t$, and all gaps $s_{i+1} - s_i$, so $\mathbb{N}$ vs $\mathbb{N}_{>0}$ vs $\mathbb{Z}$ are equivalent.
- **Natural-number subtraction:** In `s ⟨i, ...⟩ - s ⟨i - 1, ...⟩`, `s` is strictly increasing (`orderIsoOfFin`), so for $i \ge 1$ we have $s_i > s_{i-1}$ and the `ℕ` subtraction is exact (positive, never truncated to $0$).
- **Indexing:** `Set.Ico 1 t` sums $i = 1, \dots, t-1$, matching $\sum_{k=1}^{t-1} (s_{k+1} - s_k)^2$ in 1-based notation.
- **Non-emptiness of `⨅`:** For every $n \in \mathbb{N}$, finite Sidon sets of size $n$ exist (e.g., $\{3^k : k < n\}$, as in `exists_sidon_of_card`) and $Q(A) \ge 0$, so `⨅` is a genuine bounded-below infimum (never `sInf ∅ = 0`).
- **Conclusion:** Zero formalization loopholes detected; the upstream Lean statement matches the mathematical conjecture faithfully.

---

## 2. Primary Literature & 2026 Prior Art (All Opened & Verified)

1. **`[ESS94]` Erdős, Sárközy, Sós (1994)**, *On Sum Sets of Sidon Sets, I*, J. Number Theory 47 (1994), 329–347 (opened PDF pp. 1–4, 14–19):
   - Theorem 1: $|\{s \in A+A : s - d \notin A+A\}| > c_1 |A|^2$ for all $d \in \mathbb{N}$.
   - Theorem 5 (pp. 343–345): $\max_{1 \le i < t} (s_{i+1} - s_i) > c_4 \log |A|$ (via Halberstam–Roth pp. 89–90).
   - Problem 2 (p. 345): States Erdős #153.
2. **Tsoukalas et al. (2026)**, `arXiv:2605.22763` (opened PDF pp. 42–43):
   - Proves Erdős #152 (isolated elements of $A+A$): $16 I(A+A) + 100n + 16 \ge n^2$ using the 4-site lag correlation $4 P_S(h) = P_E(h) + O(n)$ for $h = 1, 2, 3$.
3. **ErdősProblemADay & Forum Thread #153 (2026)** (all five submission pages re-opened live 2026-12-31 via `erdosproblemaday.com/submission/{zzdge4,mgnd6v,5qn3nd,xfu6ev,yxb9hh}`):
   - **itsfinidi (`zzdge4`, 2026-12-20, PARTIAL):** Reviewer re-derived Lemmas 2.1–2.2. **Lemma 2.1 (zero-leakage clipped-gap partition inequality):** for disjoint-interior intervals $I_j \subset [0,2D]$, $S(A) \ge \sum_j (v_j-u_j)^2/(1 + c(I_j))$ — *this is exactly the mathematics of our Nodes 1.1–1.2* (`gap_overlap_sum`, `interval_overlap_sq_lower`, `sum_overlap_disjoint_le`). **Lemma 2.2 (sliding-window variance bound):** $\sum_u (c(u)-\mu)^2 \le H(H-1) + nH - n^2H^2/(D+H)$, i.e. our Node 2.2 `sliding_window_l2` ($\sum w_j^2 \le L^2 + nL$). **Theorem 3:** for $D/n^2 \le 5/4$, $Q(A) \ge \tfrac{8}{225}(D/n^2)^2\lfloor\log_2(1/\alpha_0)\rfloor$ via the $2K$ dyadic end-intervals $[\tfrac12\alpha_jD,\alpha_jD]$ and $[2D-\alpha_jD, 2D-\tfrac12\alpha_jD]$ with $1 + c(I_j) < 25\alpha_j^2n^2$ — *the two-endpoint dyadic mechanism of our Nodes 1.3–1.4*. Also: trivial floor $\liminf f \ge 16$, Corollary 3.1 ($\Omega(\log n)$ for diameter $n^2 + O(n^{3/2})$), exact $f(n)$ for $n \le 12$.
   - **David Balsa (`mgnd6v`, 2026-12-23, VERIFIED):** $S_{\min}(11)=476$, $S_{\min}(12)=642$, $S_{\min}(13)=794$ (reproduced by the site's referee with separate code).
   - **Juan Beltran (`5qn3nd`, 2026-12-25) and Nicolas F. Martini (`xfu6ev`, 2026-12-26):** $f(14) = 338/35$ with minimizer $\{0,1,6,17,25,43,46,58,93,97,107,120,127,129\}$ (D=129); dual independent C++17 branch-and-bound provers. Beltran's text also lists "sidon-gap-bounds ($30.58$)".
   - **Juan Sebastian Prieto (`yxb9hh`, 2026-12-24, VERIFIED 2026-12-25):** *site review (one Claude Sonnet 5.6 referee seat): "A universal constant lower bound; the question of divergence stays open … read sections 1–4 of GAPS.md line by line, including the Schur-complement certificate … No gap found. check153.py certified 256 endpoint inequalities with bound 30.140151 … **Not checked: No Lean.**"* Method: 4-site lag correlation for $h=1,2,3$ (credited to Tsoukalas et al.) + Schur test. **This is the method of our Branch 2 with a finer (continuous) kernel; our 28.22 (headline 28.19, 256-bin) is strictly weaker.**
   - **mrm-vdb/sidon-gap-bounds (GitHub, pushed 2026-12-23; `README.md`, `proof.md` opened):** $\liminf G(A) \ge \frac{152910491032464648367873346597}{4999999999999991210001021150} > 30.58209$ via signed 6-lag interactions $W=(40,26,8,-4,-6,-2)$, finite-state potential inequalities and an exact Python certificate (`exact6.py`, 39,916 test intervals). Prose + Python, no Lean. **Phantom citation flagged:** its README credits a "Bendkule, §3, 2612.03871 (28.01216893)" via an `aixiv.online` link; the real arXiv:2612.03871 is *A definability principle for coherent theories…* by Sterling & Ye (logic, unrelated). We do **not** rely on it.
   - **Minimal-diameter divergence (`leon2k2k2k`, May 2026; Yi Yu, Nov 2026, Zenodo 24701351):** $Q(A) \to \infty$ when $\operatorname{diam}(A) = (1+o(1))n^2$; logarithmic bounds in restricted regimes.
   - **C. Davis + Codex (`1337isnot1337/solved-conjectures`, commit `4cd55bbef810c29d2db17d790ceea617d0461156`):** Extensive prose + Python research notes (no Lean 4 formalization):
     - Weak-limit profile bound $Q \ge 4 \int_0^{2\kappa} \frac{ds}{(f*f)(s)}$ with $\|f\|_2^2 \le 1$; two-endpoint budget gives $\liminf f(n) \ge 22.13$.
     - Upper bound: explicit integer Sidon sets of size $n$ and diameter $O(n^2)$ with $Q(A) = O(\log n)$ and inverse-square gap tail $N_A(h) \asymp n^2 / h^2$ (`LOGARITHMIC-UPPER.md`, `GAP-TAIL.md`).
     - Barriers: cyclic Ruzsa Sidon sets have $Q_{\text{cyc}} \to 6$ (`RUZSA-CYCLIC-SIDON.md`); integer interiors of Ruzsa sets have bounded clipped cost (`RUZSA-INTEGER-INTERIOR.md`); synthetic marked lattice models satisfy all 4-point sum/difference correlation identities with $Q = O(1)$ (`CORRELATION-BARRIER.md`); independent random cusp sets with $p_j \propto N^{-1/4}\min(j+1, N-j+1)^{-1/4}$ achieve $Q = O(1)$ with multiplicity $O(\log N / \log\log N)$ (`GENUINE-SUMSET-RELAXATION.md`) but contain no $B_2[g]$ subset of size $\varepsilon \sqrt{N}$ by Saxton–Thomason containers (`DELETION-BARRIER.md`).
     - Weak Sidon equivalence (`WEAK-SIDON-LIFTS.md`) and divergence for modular extensions / dense exponential patterns (`MODULAR-EXTENSIONS.md`, `EXPONENTIAL-PATTERNS.md`, `TRANSFER.md`).
   - **Juan Sebastian Prieto (`yxb9hh`, `jsprieto10/erdos-sidon-bounds`, Dec 24, 2026):** Prose + Python exact-integer certificate (`GAPS.md`, `check153.py`, no Lean 4) combining 4-site lag correlation ($h = 1, 2, 3$) with a Schur-test integral operator to prove $\liminf_{n \to \infty} f(n) \ge 30.14$ (referee-verified on erdosproblemaday.com, see item 3).

---

## 3. Research Gap & Novelty Assessment (revised live 2026-12-31)

- **Status:** Fully **OPEN** (no complete proof or disproof exists on arXiv, `erdosproblems.com`, or `erdosproblemaday.com`; the problem page shows "Solution in Lean: no" and five PARTIAL attempts, none formal).
- **Exact frontier for universal constants:** $16$ (trivial floor, itsfinidi) $< 22.13$ (Davis–Codex, prose) $< 28.01$ ("Bendkule", phantom source — not relied on) $< 28.19$ **(ours, 256-bin kernel, Lean 4 kernel-verified, explicit $n \ge 10^{36}$; asymptotic constant $28.22$)** $< 30.14$ (Prieto, referee-verified prose + exact Python certificate) $< 30.58$ (mrm-vdb, prose + exact Python certificate). *Our constant is therefore not the best known; nothing in our note improves a numerical bound.* The 2027-01-01 upgrade raised the certified constant from $25.04$ (32-bin kernel) to $28.22$ (256-bin kernel); the step-kernel value converges to the continuous one like $M^{-0.43}$ (`experiments/KERNEL_RESCALING.md`).
- **What is genuinely new in our bundle:** (i) to our knowledge the **first fully machine-checked** universal lower bound for #153 (the problem page lists no Lean solution; none of the five prior attempts contains a formal proof) — every step, including all $256\times256$ integer certificate inequalities, is verified by the Lean 4 kernel with standard axioms only, and the statement is proved for the exact upstream constant `Erdos153.f` (verbatim-copy bridge `f_eq_upstream` + `rfl`-check against the imported genuine module); (ii) an **explicit finite-$n$** statement (`|A| ≥ 10^36 ⇒ Q(A) ≥ 28.19`), whereas all prior constants are asymptotic `liminf` statements; (iii) a Lean-formalized **any-diameter** two-endpoint shell/dyadic inequality (Nodes 1.3–1.4) whose corollaries `Ω(log n/M²)` and `Ω(log log n)` hold under a dyadic endpoint-density hypothesis rather than a near-minimal-diameter hypothesis — a modest generalization of itsfinidi's Theorem 3, offered as a tool, not as a new idea; (iv) the quantitative step-kernel scaling study (`experiments/KERNEL_RESCALING.md`) showing the exact certified constant for $M=32,64,128,256,512$ bins and the $M^{-0.43}$ law toward the continuous limit $\approx 30.3$.
- **Divergence regimes known:** $D = (1+o(1))n^2$, $D/n^2 \to \infty$, $D \le n^2 + O(n^{3/2})$ (itsfinidi Cor. 3.1), modular extensions, structured exponential patterns. The open core (bounded-$Q$ two-ended cusp densities) is unchanged — see `RESEARCH.md` §1.
- **Decision:** `PROCEED` with claim **`partial`**, positioned honestly as a formal-verification result with full attribution; no claim of priority for any mathematical idea or constant.
