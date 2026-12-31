# Gate 1 — Literature & Statement Fidelity Audit: Erdős Problem #25

## 1. Exact Problem Statement & Formalization Fidelity

- **Authoritative statement (`erdosproblems.com/25`, Erdős–Graham / Erdős 1995)**:
  Let $n_1 < n_2 < \cdots$ be an arbitrary strictly increasing sequence of positive integers, each with an associated single residue class $a_i \pmod{n_i}$. Let $A$ be the set of integers $n \in \mathbb{N}$ such that for every $i$, either $n < n_i$ or $n \not\equiv a_i \pmod{n_i}$. Must the logarithmic density of $A$ exist?
- **Upstream Lean 4 formalization (`FormalConjectures/ErdosProblems/25.lean`)**:
  ```lean
  theorem erdos_25 :
      ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), (∀ i, 0 < seq_n i) → StrictMono seq_n →
        ∃ d, Set.HasLogDensity
          { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d
  ```
- **Loophole audit**: No `ℕ` subtraction traps, no `sSup ∅ = 0` issues, positivity `0 < seq_n i` explicitly enforced, delayed cutoff `(x : ℤ) < seq_n i` matches the intended mathematical statement verbatim.

## 2. Live Prior-Art & Competition Check (Verified 2026-12-30 / Re-verified 2026-12-31)

1. **Davenport & Erdős (1951)** (*On sequences of positive integers*, J. Indian Math. Soc. 15, 19–24): Proved existence of logarithmic density in the unshifted ($a_i \equiv 0$) case, where the logarithmic density equals the lower asymptotic density of the set of multiples.
2. **Erdős Problem #486 (`https://www.erdosproblems.com/486`, multi-residue generalization)**: Generalizes #25 by allowing arbitrary subsets $X_n \subseteq \mathbb{Z}/n\mathbb{Z}$ per modulus. The `erdosproblems.com/486` entry notes a 2026 preprint by S. Wang (`https://github.com/ShouqiaoW/erdos/blob/main/486/paper.pdf`) claiming a negative answer to #486 via a multi-residue delayed-sieve construction.
3. **P. Chojecki (19 March 2026)** (`ulam.ai/research/erdos25.pdf`, cited in `erdosproblems.com/forum/thread/25` and `royim7`): Proved special cases of #25 including summable reciprocals ($\sum 1/n_i < \infty$) and pairwise coprime moduli.
4. **Juan Camilo Osorio Oviedo (29 December 2026, `erdosproblemaday.com/submission/royim7`)**: Proved the **coherent** case ($a_q \equiv a_r \pmod{\gcd(q, r)}$ for all $q, r$, i.e., a single common profinite shift $b \in \widehat{\mathbb{Z}}$), establishing $\nu_X(B) \ll \beta \log(e/\beta)$ uniformly in $X$ and $b$. Explicitly leaves the **incoherent** case open (*"Pairs prescribing opposite parities at even moduli already fall outside its hypothesis. The general question remains open in this work."*).
5. **Other `erdosproblemaday.com/problem/25` submissions (`stgcnu`, `agxd3y`, `9kdyj4`, `9sdnbe`, `4g4rzh`)**: None are Lean-formalized (`stgcnu` is an erratum; the rest are unverified prose submissions).
6. **Novelty of our contribution**:
   - No prior submission or preprint provides a **Lean 4 mechanically verified** theorem for the **completely arbitrary (non-coherent)** residue case of Erdős #25.
   - Our result proves exact **all-order moment domination** $\mathbb{E}[f_{Q,a}^k] \le \mathbb{E}[f_{Q,0}^k]$ (for every $k \in \mathbb{N}$ and completely arbitrary incoherent $a_q \pmod q$), exact **second-moment Cauchy–Schwarz footprint lower bound**, and an **explicit, non-asymptotic single-scale footprint lower bound**
     $$\mu(Q, a) \ge \frac{|Q'|}{4 Q_0 T} \qquad\text{and}\qquad \mu(Q, a) \ge \frac{\delta^2}{16 H_{Q_0}} \ge \frac{\delta^2}{16 (\log Q_0 + 1)}$$
     for every $Q_0 \ge 1$, every nonempty $Q \subseteq [\lceil Q_0/2 \rceil, Q_0]$ of density $\delta = |Q|/Q_0 > 0$, and every incoherent residue assignment $a : \mathbb{N} \to \mathbb{Z}$, together with an explicit Lean-4-formalized pointwise equivalence (`delayedSiftedSet_eq_eventually`) linking the periodic complement to the exact delayed-sieve predicate of `FormalConjectures/ErdosProblems/25.lean`.
   - In particular, whenever a dyadic block has density $\delta \gg (\log Q_0)^{-C}$ (for fixed $C \ge 0$, including $\delta = \Theta(1)$), its single-scale periodic footprint is $\Omega((\log Q_0)^{-(2C+1)})$ and therefore **cannot decay super-polynomially in $(\log Q_0)^{-1}$** (e.g., $\exp(-\Omega(\sqrt{\log Q_0}))$), regardless of how incoherently the residues $a_q$ are chosen.

## 3. Honest Scope
This is an honest, verified **partial** structural result on Erdős Problem #25. Because $(\log Q_0)^{-1}$ remains summable across doubly-exponential scales $Q_{0,j} = 2^{2^j}$, this single-scale lower bound does not by itself settle the full general incoherent question of Erdős #25, which remains **open**.

GATE1_DECISION: PROCEED
