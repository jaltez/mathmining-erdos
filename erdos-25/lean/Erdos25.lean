import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moment Domination & Explicit Single-Scale Footprint Lower Bounds for Erdős Problem #25

We establish a fully formal, non-asymptotic obstruction for the **general (arbitrary, non-coherent)**
single-residue congruence sieves of Erdős Problem #25 (`FormalConjectures.ErdosProblems.«25»`):

1. **All-Order Moment Domination (`moment_one_eq`, `moment_domination`)**:
   For every finite set `Q : Finset ℕ` of positive moduli, every *arbitrary* residue assignment
   `a : ℕ → ℤ` (no coherence condition assumed), and every `k : ℕ`, the `k`-th moment of the
   covering multiplicity `f_{Q,a}(x)` on `ℤ / lcm(Q) ℤ` is dominated by the coherent-zero
   multiplicity `f_{Q,0}(x)`, with exact equality at `k = 1`.
2. **Cauchy–Schwarz / Paley–Zygmund Footprint Lower Bound (`cauchy_schwarz_footprint`)**:
   For every `Q' ⊆ Q` and every arbitrary `a : ℕ → ℤ`,
   `(∑ q ∈ Q', 1/q)^2 ≤ periodicDensity Q a * ∑ q ∈ Q', ∑ r ∈ Q', 1 / lcm(q, r)`.
3. **Divisor-Truncated Single-Scale Bound (`divisor_truncated_footprint`)**:
   For `Q ⊆ [⌈Q₀/2⌉, Q₀]` and `Q' ⊆ Q` with `τ(q) ≤ T` on `Q'`,
   `∑ q, r ∈ Q', 1/lcm(q, r) ≤ 4 |Q'| T / Q₀` and `periodicDensity Q a ≥ |Q'| / (4 Q₀ T)`.
4. **Unconditional Density-Only Lower Bound (`single_scale_footprint_harmonic`, `single_scale_footprint_log`)**:
   For every `Q₀ ≥ 1`, every nonempty `Q ⊆ [⌈Q₀/2⌉, Q₀]` of density `δ = |Q|/Q₀`, and every
   arbitrary `a : ℕ → ℤ`,
   `periodicDensity Q a ≥ δ^2 / (16 * H_{Q₀}) ≥ δ^2 / (16 * (log Q₀ + 1))`.
5. **Bridge to the Delayed Sieve of Erdős #25 (`delayedSiftedSet_eq_eventually`)**:
   Proves that for all `x ≥ Q.sup id`, the delayed-sieve predicate of `FormalConjectures.ErdosProblems.«25»`
   agrees pointwise with the complement of the periodic congruence union `⋃_{q ∈ Q} [a q]_q`.
-/

open Finset Real

namespace Erdos25Footprint

/-- Least common multiple of a finite set of natural numbers. -/
def lcmAll (Q : Finset ℕ) : ℕ := Q.lcm id

/-- Covering multiplicity of `(Q, a)` at `x : ℕ`. -/
def mult (Q : Finset ℕ) (a : ℕ → ℤ) (x : ℕ) : ℕ :=
  (Q.filter (fun q : ℕ => (x : ℤ) ≡ a q [ZMOD (q : ℤ)])).card

/-- Number of residues in `[0, M)` covered by at least one class `a q (mod q)` for `q ∈ Q`. -/
def unionCard (Q : Finset ℕ) (a : ℕ → ℤ) (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun x : ℕ => ∃ q ∈ Q, (x : ℤ) ≡ a q [ZMOD (q : ℤ)])).card

/-- Exact periodic union density (Haar measure in `ℤ̂`) of `⋃_{q ∈ Q} [a q]_q`. -/
noncomputable def periodicDensity (Q : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  (unionCard Q a (lcmAll Q) : ℝ) / (lcmAll Q : ℝ)

/-- Harmonic number `H_n = ∑_{d=1}^n 1/d`. -/
noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ)

/-- Finite-family delayed sieve set matching the exact predicate of `Erdos25.erdos_25`. -/
def delayedSiftedSet (Q : Finset ℕ) (a : ℕ → ℤ) : Set ℕ :=
  { x : ℕ | ∀ q ∈ Q, (x : ℤ) < q ∨ ¬((x : ℤ) ≡ a q [ZMOD (q : ℤ)]) }

/- ### Part 1: Basic Divisibility & Exact Congruence Counting on `[0, L)` -/

lemma lcmAll_pos {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q) : 0 < lcmAll Q := by
  unfold lcmAll
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨q, hq, hq0⟩
  exact Nat.ne_of_gt (hQ q hq) hq0

lemma dvd_lcmAll {Q : Finset ℕ} {q : ℕ} (hq : q ∈ Q) : q ∣ lcmAll Q :=
  Finset.dvd_lcm hq

/-- Exact number of integers in `[0, L)` congruent to `r (mod M)` when `M ∣ L` and `0 < M`. -/
lemma card_modEq_range {L M : ℕ} (hM : 0 < M) (hML : M ∣ L) (r : ℤ) :
    ((Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD (M : ℤ)])).card = L / M := by
  have hMi : (M : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hM
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  set r0 : ℕ := (r % (M : ℤ)).toNat
  have hr0_int : (r0 : ℤ) = r % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r hMi)
  have hr0_lt : r0 < M := by
    have hlt : r % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos r hMpos
    omega
  have hr0_mod : (r0 : ℤ) ≡ r [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hr0_int, Int.emod_emod]
  have hL_eq : M * (L / M) = L := Nat.mul_div_cancel' hML
  symm
  rw [← Finset.card_range (L / M)]
  refine Finset.card_bij (fun k _ => k * M + r0) ?hi ?hinj ?hsurj
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc k * M + r0 < k * M + M := Nat.add_lt_add_left hr0_lt _
        _ = (k + 1) * M := by ring
        _ ≤ (L / M) * M := Nat.mul_le_mul_right M hk
        _ = L := by rw [Nat.mul_comm, hL_eq]
    · have h1 : ((k * M + r0 : ℕ) : ℤ) ≡ (r0 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.ModEq]
        push_cast
        rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
      exact h1.trans hr0_mod
  · intro k1 _ k2 _ h
    have h1 : k1 * M = k2 * M := by omega
    exact Nat.eq_of_mul_eq_mul_right hM h1
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hxL, hxmod⟩
    have hx_r0 : (x : ℤ) % (M : ℤ) = (r0 : ℤ) := by
      have h1 : (x : ℤ) % (M : ℤ) = r % (M : ℤ) := hxmod
      rw [h1, hr0_int]
    have hx_mod_nat : x % M = r0 := by
      have : ((x % M : ℕ) : ℤ) = (r0 : ℤ) := by
        rw [Int.natCast_emod, hx_r0]
      exact_mod_cast this
    refine ⟨x / M, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [hL_eq]; exact hxL)
    · have := Nat.div_add_mod x M
      rw [hx_mod_nat] at this
      linarith

/-- For any tuple `f : Fin k → ℕ` of positive divisors of `L` with `M = lcm(f)`,
the intersection of congruence classes on `[0, L)` has size at most `L / M`. -/
lemma card_inter_modEq_le {k L : ℕ} {f : Fin k → ℕ} (hf_pos : ∀ i, 0 < f i)
    (hf_dvd : ∀ i, f i ∣ L) (a : ℕ → ℤ) :
    ((Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ a (f i) [ZMOD (f i : ℤ)])).card
      ≤ L / (Finset.univ.lcm f) := by
  set M := Finset.univ.lcm f
  have hM_pos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi0⟩
    exact Nat.ne_of_gt (hf_pos i) hi0
  have hML : M ∣ L := Finset.lcm_dvd (fun i _ => hf_dvd i)
  set S := (Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ a (f i) [ZMOD (f i : ℤ)])
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x0, hx0⟩
    rw [Finset.mem_filter] at hx0
    have hsub : S ⊆ (Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ (x0 : ℤ) [ZMOD (M : ℤ)]) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [Int.modEq_iff_dvd]
      have hdvd_nat : M ∣ (x0 - x : ℤ).natAbs := by
        apply Finset.lcm_dvd
        intro i _
        have hi : (x : ℤ) ≡ (x0 : ℤ) [ZMOD (f i : ℤ)] := (hx.2 i).trans (hx0.2 i).symm
        rw [Int.modEq_iff_dvd] at hi
        exact Int.natCast_dvd.mp hi
      exact Int.natCast_dvd.mpr hdvd_nat
    calc S.card ≤ ((Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ (x0 : ℤ) [ZMOD (M : ℤ)])).card :=
          Finset.card_le_card hsub
      _ = L / M := card_modEq_range hM_pos hML (x0 : ℤ)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- For the coherent-zero assignment `a ≡ 0`, the intersection size is exact: `L / lcm(f)`. -/
lemma card_inter_modEq_zero {k L : ℕ} {f : Fin k → ℕ} (hf_pos : ∀ i, 0 < f i)
    (hf_dvd : ∀ i, f i ∣ L) :
    ((Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ 0 [ZMOD (f i : ℤ)])).card
      = L / (Finset.univ.lcm f) := by
  set M := Finset.univ.lcm f
  have hM_pos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi0⟩
    exact Nat.ne_of_gt (hf_pos i) hi0
  have hML : M ∣ L := Finset.lcm_dvd (fun i _ => hf_dvd i)
  have heq :
      (Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ 0 [ZMOD (f i : ℤ)]) =
      (Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ 0 [ZMOD (M : ℤ)]) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      rw [Int.modEq_zero_iff_dvd]
      have : M ∣ x := by
        apply Finset.lcm_dvd
        intro i _
        have hi := h i
        rw [Int.modEq_zero_iff_dvd] at hi
        exact_mod_cast hi
      exact_mod_cast this
    · intro h i
      rw [Int.modEq_zero_iff_dvd] at h ⊢
      have hfi : (f i : ℤ) ∣ (M : ℤ) := by
        exact_mod_cast (Finset.dvd_lcm (Finset.mem_univ i) : f i ∣ M)
      exact dvd_trans hfi h
  rw [heq]
  exact card_modEq_range hM_pos hML 0

/- ### Part 2: Theorem 1 — Exact All-Order Moment Domination -/

/-- Exact expansion of `(mult Q a x)^k` as a sum over `k`-tuples in `Q`. -/
lemma mult_pow_eq_sum_tuples (Q : Finset ℕ) (a : ℕ → ℤ) (x k : ℕ) :
    (mult Q a x) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
        if (∀ i : Fin k, (x : ℤ) ≡ a (f i) [ZMOD (f i : ℤ)]) then 1 else 0 := by
  unfold mult
  have hcard :
      ((Q.filter (fun q : ℕ => (x : ℤ) ≡ a q [ZMOD (q : ℤ)])).card) ^ k =
      (Fintype.piFinset (fun _ : Fin k => Q.filter (fun q : ℕ => (x : ℤ) ≡ a q [ZMOD (q : ℤ)]))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← Finset.card_filter]
  apply congrArg Finset.card
  ext f
  simp only [Fintype.mem_piFinset, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · intro ⟨h1, h2⟩ i
    exact ⟨h1 i, h2 i⟩

/-- **Theorem 1a (First-moment invariance)**: For any finite `Q ⊂ ℕ_{>0}` and arbitrary `a`,
`E[f_{Q,a}] = ∑_{q ∈ Q} 1/q = E[f_{Q,0}]`. -/
theorem moment_one_eq {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q) (a : ℕ → ℤ) :
    (∑ x ∈ Finset.range (lcmAll Q), (mult Q a x : ℝ)) / (lcmAll Q : ℝ) =
      ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
  set L := lcmAll Q
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast lcmAll_pos hQ
  have hsum :
      (∑ x ∈ Finset.range L, (mult Q a x : ℝ)) =
      ∑ q ∈ Q, ((L / q : ℕ) : ℝ) := by
    calc (∑ x ∈ Finset.range L, (mult Q a x : ℝ))
        = ∑ x ∈ Finset.range L, ∑ q ∈ Q,
            if (x : ℤ) ≡ a q [ZMOD (q : ℤ)] then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          unfold mult
          rw [Finset.card_filter, Nat.cast_sum]
          simp
      _ = ∑ q ∈ Q, ∑ x ∈ Finset.range L,
            if (x : ℤ) ≡ a q [ZMOD (q : ℤ)] then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ q ∈ Q, ((L / q : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl (fun q hq => ?_)
          have hc : ((Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ a q [ZMOD (q : ℤ)])).card = L / q :=
            card_modEq_range (hQ q hq) (dvd_lcmAll hq) (a q)
          rw [← hc, Finset.card_filter, Nat.cast_sum]
          simp
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hQ q hq
  have hdiv : ((L / q : ℕ) : ℝ) * (q : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_lcmAll hq)
  rw [← div_eq_mul_inv]
  field_simp [ne_of_gt hL_pos, ne_of_gt hq_pos]
  linarith

/-- **Theorem 1b (All-order moment domination)**: For every `k : ℕ` and arbitrary incoherent
residue assignment `a : ℕ → ℤ`, `E[f_{Q,a}^k] ≤ E[f_{Q,0}^k]`. -/
theorem moment_domination {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q) (a : ℕ → ℤ) (k : ℕ) :
    (∑ x ∈ Finset.range (lcmAll Q), (mult Q a x : ℝ) ^ k) / (lcmAll Q : ℝ) ≤
      (∑ x ∈ Finset.range (lcmAll Q), (mult Q (fun _ => 0) x : ℝ) ^ k) / (lcmAll Q : ℝ) := by
  set L := lcmAll Q
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast lcmAll_pos hQ
  apply div_le_div_of_nonneg_right _ (le_of_lt hL_pos)
  suffices hnat :
      ∑ x ∈ Finset.range L, (mult Q a x) ^ k ≤
        ∑ x ∈ Finset.range L, (mult Q (fun _ => 0) x) ^ k by
    exact_mod_cast hnat
  calc ∑ x ∈ Finset.range L, (mult Q a x) ^ k
      = ∑ x ∈ Finset.range L, ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
          if (∀ i : Fin k, (x : ℤ) ≡ a (f i) [ZMOD (f i : ℤ)]) then 1 else 0 := by
        refine Finset.sum_congr rfl (fun x _ => mult_pow_eq_sum_tuples Q a x k)
    _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
          ((Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ a (f i) [ZMOD (f i : ℤ)])).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.card_filter]
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
          ((Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ 0 [ZMOD (f i : ℤ)])).card := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        rw [Fintype.mem_piFinset] at hf
        have hpos : ∀ i, 0 < f i := fun i => hQ (f i) (hf i)
        have hdvd : ∀ i, f i ∣ L := fun i => dvd_lcmAll (hf i)
        rw [card_inter_modEq_zero hpos hdvd]
        exact card_inter_modEq_le hpos hdvd a
    _ = ∑ x ∈ Finset.range L, (mult Q (fun _ => 0) x) ^ k := by
        symm
        calc ∑ x ∈ Finset.range L, (mult Q (fun _ => 0) x) ^ k
            = ∑ x ∈ Finset.range L, ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
                if (∀ i : Fin k, (x : ℤ) ≡ 0 [ZMOD (f i : ℤ)]) then 1 else 0 := by
              refine Finset.sum_congr rfl (fun x _ => mult_pow_eq_sum_tuples Q (fun _ => 0) x k)
          _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => Q),
                ((Finset.range L).filter (fun x : ℕ => ∀ i : Fin k, (x : ℤ) ≡ 0 [ZMOD (f i : ℤ)])).card := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun f _ => ?_)
              rw [Finset.card_filter]

/-- Exact formula for the coherent second moment: `E[f_{Q,0}^2] = ∑_{q, r ∈ Q} 1 / lcm(q, r)`. -/
theorem moment_two_zero_eq {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q) :
    (∑ x ∈ Finset.range (lcmAll Q), (mult Q (fun _ => 0) x : ℝ) ^ 2) / (lcmAll Q : ℝ) =
      ∑ q ∈ Q, ∑ r ∈ Q, (1 : ℝ) / (Nat.lcm q r : ℝ) := by
  set L := lcmAll Q
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast lcmAll_pos hQ
  have hsum :
      (∑ x ∈ Finset.range L, (mult Q (fun _ => 0) x : ℝ) ^ 2) =
        ∑ q ∈ Q, ∑ r ∈ Q, ((L / Nat.lcm q r : ℕ) : ℝ) := by
    have hsq : ∀ x : ℕ, (mult Q (fun _ => 0) x : ℝ) ^ 2 =
        ∑ q ∈ Q, ∑ r ∈ Q,
          if ((x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ (x : ℤ) ≡ 0 [ZMOD (r : ℤ)]) then (1 : ℝ) else 0 := by
      intro x
      unfold mult
      rw [sq, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => ?_))
      by_cases h1 : (x : ℤ) ≡ 0 [ZMOD (q : ℤ)] <;> by_cases h2 : (x : ℤ) ≡ 0 [ZMOD (r : ℤ)] <;>
        simp [h1, h2]
    calc ∑ x ∈ Finset.range L, (mult Q (fun _ => 0) x : ℝ) ^ 2
        = ∑ x ∈ Finset.range L, ∑ q ∈ Q, ∑ r ∈ Q,
            if ((x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ (x : ℤ) ≡ 0 [ZMOD (r : ℤ)]) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl (fun x _ => hsq x)
      _ = ∑ q ∈ Q, ∑ x ∈ Finset.range L, ∑ r ∈ Q,
            if ((x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ (x : ℤ) ≡ 0 [ZMOD (r : ℤ)]) then (1 : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ q ∈ Q, ∑ r ∈ Q, ∑ x ∈ Finset.range L,
            if ((x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ (x : ℤ) ≡ 0 [ZMOD (r : ℤ)]) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
      _ = ∑ q ∈ Q, ∑ r ∈ Q, ((L / Nat.lcm q r : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun r hr => ?_))
          have hpos : 0 < Nat.lcm q r := Nat.lcm_pos (hQ q hq) (hQ r hr)
          have hdvd : Nat.lcm q r ∣ L := Nat.lcm_dvd (dvd_lcmAll hq) (dvd_lcmAll hr)
          have hfilt :
              (Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ 0 [ZMOD (q : ℤ)] ∧ (x : ℤ) ≡ 0 [ZMOD (r : ℤ)]) =
              (Finset.range L).filter (fun x : ℕ => (x : ℤ) ≡ 0 [ZMOD (Nat.lcm q r : ℤ)]) := by
            ext x
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            rw [Int.modEq_zero_iff_dvd, Int.modEq_zero_iff_dvd, Int.modEq_zero_iff_dvd]
            constructor
            · rintro ⟨hqx, hrx⟩
              have h1 : q ∣ x := by exact_mod_cast hqx
              have h2 : r ∣ x := by exact_mod_cast hrx
              exact_mod_cast Nat.lcm_dvd h1 h2
            · intro hlx
              have h3 : Nat.lcm q r ∣ x := by exact_mod_cast hlx
              exact ⟨by exact_mod_cast dvd_trans (Nat.dvd_lcm_left q r) h3,
                     by exact_mod_cast dvd_trans (Nat.dvd_lcm_right q r) h3⟩
          have hc := card_modEq_range hpos hdvd 0
          rw [← hfilt, Finset.card_filter] at hc
          rw [← hc, Nat.cast_sum]
          simp
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hm_pos : (0 : ℝ) < (Nat.lcm q r : ℝ) := by exact_mod_cast Nat.lcm_pos (hQ q hq) (hQ r hr)
  have hdvd : Nat.lcm q r ∣ L := Nat.lcm_dvd (dvd_lcmAll hq) (dvd_lcmAll hr)
  have hdiv : ((L / Nat.lcm q r : ℕ) : ℝ) * (Nat.lcm q r : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [← div_eq_mul_inv]
  field_simp [ne_of_gt hL_pos, ne_of_gt hm_pos]
  linarith

/- ### Part 3: Period-Invariance, Monotonicity & Theorem 2 (Cauchy–Schwarz Footprint) -/

/-- Multiplying the period `L` by any `c` scales `unionCard` by `c` whenever every `q ∈ Q` divides `L`. -/
lemma unionCard_mul {Q : Finset ℕ} {L c : ℕ} (hL : 0 < L) (hdvd : ∀ q ∈ Q, q ∣ L) (a : ℕ → ℤ) :
    unionCard Q a (L * c) = unionCard Q a L * c := by
  have hrhs : unionCard Q a L * c =
      (((Finset.range L).filter (fun x : ℕ => ∃ q ∈ Q, (x : ℤ) ≡ a q [ZMOD (q : ℤ)])) ×ˢ
        Finset.range c).card := by
    unfold unionCard
    rw [Finset.card_product, Finset.card_range]
  rw [hrhs]
  unfold unionCard
  symm
  refine Finset.card_bij (fun p _ => p.2 * L + p.1) ?hi ?hinj ?hsurj
  · intro ⟨r, j⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
    rcases hp with ⟨⟨hrL, ⟨q, hq, hmod⟩⟩, hjc⟩
    rw [Finset.mem_filter, Finset.mem_range]
    dsimp only at hrL hjc hmod ⊢
    refine ⟨?_, q, hq, ?_⟩
    · calc j * L + r < j * L + L := Nat.add_lt_add_left hrL _
        _ = (j + 1) * L := by ring
        _ ≤ c * L := Nat.mul_le_mul_right L hjc
        _ = L * c := Nat.mul_comm c L
    · have hqL : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast hdvd q hq
      have h1 : ((j * L + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        push_cast
        have : (r : ℤ) - ((j : ℤ) * (L : ℤ) + (r : ℤ)) = -((j : ℤ) * (L : ℤ)) := by ring
        rw [this]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right hqL (j : ℤ))
      exact h1.trans hmod
  · intro ⟨r1, j1⟩ hp1 ⟨r2, j2⟩ hp2 heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp1 hp2
    dsimp only at hp1 hp2 heq
    have hr1 : r1 < L := hp1.1.1
    have hr2 : r2 < L := hp2.1.1
    have hj : j1 = j2 := by
      have h1 : (j1 * L + r1) / L = j1 := by
        rw [Nat.mul_comm j1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr1, add_zero]
      have h2 : (j2 * L + r2) / L = j2 := by
        rw [Nat.mul_comm j2 L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr2, add_zero]
      rw [← h1, ← h2, heq]
    subst hj
    have hr : r1 = r2 := by omega
    subst hr
    rfl
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hxLc, ⟨q, hq, hmod⟩⟩
    refine ⟨(x % L, x / L), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt x hL, q, hq, ?_⟩, Nat.div_lt_of_lt_mul hxLc⟩
      have hqL : (q : ℤ) ∣ (L : ℤ) := by exact_mod_cast hdvd q hq
      have h1 : ((x % L : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hxdiv : x = (x / L) * L + x % L := by
          have := Nat.div_add_mod x L
          linarith
        have hsub : (x : ℤ) - ((x % L : ℕ) : ℤ) = ((x / L : ℕ) : ℤ) * (L : ℤ) := by
          omega
        rw [hsub]
        exact dvd_mul_of_dvd_right hqL _
      exact h1.trans hmod
    · have := Nat.div_add_mod x L
      linarith

/-- Period invariance: evaluating the union fraction on any positive multiple `M` of `lcmAll Q`
yields `periodicDensity Q a`. -/
lemma periodicDensity_eq_of_dvd {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 0 < q) {M : ℕ}
    (hM : 0 < M) (hLM : lcmAll Q ∣ M) (a : ℕ → ℤ) :
    (unionCard Q a M : ℝ) / (M : ℝ) = periodicDensity Q a := by
  unfold periodicDensity
  set L := lcmAll Q
  have hL : 0 < L := lcmAll_pos hQ
  have hc_pos : 0 < M / L := Nat.div_pos (Nat.le_of_dvd hM hLM) hL
  have hMc : L * (M / L) = M := Nat.mul_div_cancel' hLM
  rw [← hMc, unionCard_mul hL (fun q hq => dvd_lcmAll hq) a]
  push_cast
  have hc_ne : ((M / L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc_pos
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  field_simp [hc_ne, hL_ne]

/-- Monotonicity of `periodicDensity` with respect to enlarging the modulus set `Q' ⊆ Q`. -/
lemma periodicDensity_mono {Q' Q : Finset ℕ} (hsub : Q' ⊆ Q) (hQ : ∀ q ∈ Q, 0 < q) (a : ℕ → ℤ) :
    periodicDensity Q' a ≤ periodicDensity Q a := by
  have hQ' : ∀ q ∈ Q', 0 < q := fun q hq => hQ q (hsub hq)
  have hL : 0 < lcmAll Q := lcmAll_pos hQ
  have hdiv : lcmAll Q' ∣ lcmAll Q := Finset.lcm_dvd (fun q hq => dvd_lcmAll (hsub hq))
  rw [← periodicDensity_eq_of_dvd hQ' hL hdiv a]
  unfold periodicDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : unionCard Q' a (lcmAll Q) ≤ unionCard Q a (lcmAll Q) := by
    unfold unionCard
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hx1, q, hq, hmod⟩
    exact ⟨hx1, q, hsub hq, hmod⟩
  exact_mod_cast hcard

/-- **Theorem 2 (Cauchy–Schwarz / Paley–Zygmund Footprint Lower Bound)**:
Valid for every `Q' ⊆ Q` and every arbitrary (incoherent) residue assignment `a`. -/
theorem cauchy_schwarz_footprint {Q' Q : Finset ℕ} (hsub : Q' ⊆ Q) (hQ : ∀ q ∈ Q, 0 < q)
    (a : ℕ → ℤ) :
    (∑ q ∈ Q', (1 : ℝ) / (q : ℝ)) ^ 2 ≤
      periodicDensity Q a * (∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ)) := by
  have hQ' : ∀ q ∈ Q', 0 < q := fun q hq => hQ q (hsub hq)
  set L := lcmAll Q'
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast lcmAll_pos hQ'
  set S := (Finset.range L).filter (fun x : ℕ => ∃ q ∈ Q', (x : ℤ) ≡ a q [ZMOD (q : ℤ)])
  have hzero : ∀ x ∈ Finset.range L, x ∉ S → (mult Q' a x : ℝ) = 0 := by
    intro x hx hnot
    have hnone : ∀ q ∈ Q', ¬((x : ℤ) ≡ a q [ZMOD (q : ℤ)]) := by
      intro q hq hmod
      exact hnot (Finset.mem_filter.mpr ⟨hx, q, hq, hmod⟩)
    unfold mult
    have hemp : Q'.filter (fun q : ℕ => (x : ℤ) ≡ a q [ZMOD (q : ℤ)]) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact hnone
    simp [hemp]
  have hsum1 : ∑ x ∈ Finset.range L, (mult Q' a x : ℝ) = ∑ x ∈ S, (mult Q' a x : ℝ) := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  have hsum2 : ∑ x ∈ Finset.range L, (mult Q' a x : ℝ) ^ 2 = ∑ x ∈ S, (mult Q' a x : ℝ) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hnot => ?_)
    rw [hzero x hx hnot, zero_pow (by norm_num)]
  have hCS : (∑ x ∈ S, (mult Q' a x : ℝ)) ^ 2 ≤
      (S.card : ℝ) * (∑ x ∈ S, (mult Q' a x : ℝ) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  rw [← hsum1, ← hsum2] at hCS
  have hCS_div :
      ((∑ x ∈ Finset.range L, (mult Q' a x : ℝ)) / (L : ℝ)) ^ 2 ≤
        ((S.card : ℝ) / (L : ℝ)) * ((∑ x ∈ Finset.range L, (mult Q' a x : ℝ) ^ 2) / (L : ℝ)) := by
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hCS (le_of_lt hL2)
  have h1 := moment_one_eq hQ' a
  have h2 := moment_domination hQ' a 2
  have h2z := moment_two_zero_eq hQ'
  have hmono := periodicDensity_mono hsub hQ a
  have hS_eq : ((S.card : ℝ) / (L : ℝ)) = periodicDensity Q' a := rfl
  have hnonneg : 0 ≤ ∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ) := by
    refine Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun r _ => by positivity))
  have hpd_nonneg : 0 ≤ periodicDensity Q' a := by
    unfold periodicDensity; positivity
  calc (∑ q ∈ Q', (1 : ℝ) / (q : ℝ)) ^ 2
      = ((∑ x ∈ Finset.range L, (mult Q' a x : ℝ)) / (L : ℝ)) ^ 2 := by rw [h1]
    _ ≤ periodicDensity Q' a *
          ((∑ x ∈ Finset.range L, (mult Q' a x : ℝ) ^ 2) / (L : ℝ)) := by
        rw [← hS_eq]; exact hCS_div
    _ ≤ periodicDensity Q' a *
          ((∑ x ∈ Finset.range L, (mult Q' (fun _ => 0) x : ℝ) ^ 2) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hpd_nonneg
    _ = periodicDensity Q' a * (∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ)) := by
        rw [h2z]
    _ ≤ periodicDensity Q a * (∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ)) :=
        mul_le_mul_of_nonneg_right hmono hnonneg

/- ### Part 4: Theorem 3 — Divisor-Truncated Single-Scale Footprint Lower Bound -/

/-- Number of multiples of `d` in `[1, Q₀]` is at most `Q₀ / d`. -/
lemma card_multiples_Icc_le (Q₀ d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 Q₀).filter (fun q => d ∣ q)).card ≤ Q₀ / d := by
  have hle : ((Finset.Icc 1 Q₀).filter (fun q => d ∣ q)).card ≤ (Finset.range (Q₀ / d)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q / d - 1) ?hmaps ?hinj
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨hq1, hqQ⟩, hdq⟩
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hd
      have hqd_le : q / d ≤ Q₀ / d := Nat.div_le_div_right hqQ
      omega
    · intro q1 hq1 q2 hq2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq1 hq2
      dsimp only at heq
      have h1 : 1 ≤ q1 / d := Nat.div_pos (Nat.le_of_dvd hq1.1.1 hq1.2) hd
      have h2 : 1 ≤ q2 / d := Nat.div_pos (Nat.le_of_dvd hq2.1.1 hq2.2) hd
      have hd_eq : q1 / d = q2 / d := by omega
      calc q1 = d * (q1 / d) := (Nat.mul_div_cancel' hq1.2).symm
        _ = d * (q2 / d) := by rw [hd_eq]
        _ = q2 := Nat.mul_div_cancel' hq2.2
  simpa [Finset.card_range] using hle

/-- Bound on `∑_{q, r ∈ Q'} 1 / lcm(q, r)` when `Q' ⊆ [⌈Q₀/2⌉, Q₀]` and `τ(q) ≤ T` on `Q'`. -/
lemma sum_inv_lcm_le {Q₀ : ℕ} (hQ₀ : 0 < Q₀) {Q' : Finset ℕ}
    (hdyadic : ∀ q ∈ Q', Q₀ ≤ 2 * q ∧ q ≤ Q₀)
    {T : ℝ} (hT : ∀ q ∈ Q', (q.divisors.card : ℝ) ≤ T) :
    ∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ) ≤
      4 * (Q'.card : ℝ) * T / (Q₀ : ℝ) := by
  have hQ'_pos : ∀ q ∈ Q', 0 < q := fun q hq => by
    have := (hdyadic q hq).1; omega
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  -- Step 1: 1 / lcm(q, r) = gcd(q, r) / (q * r) ≤ (4 / Q₀^2) * gcd(q, r)
  have hstep1 :
      ∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ) ≤
        (4 / (Q₀ : ℝ) ^ 2) * ∑ q ∈ Q', ∑ r ∈ Q', (Nat.gcd q r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hQ'_pos q hq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hQ'_pos r hr
    have hlcm_pos : (0 : ℝ) < (Nat.lcm q r : ℝ) := by
      exact_mod_cast Nat.lcm_pos (hQ'_pos q hq) (hQ'_pos r hr)
    have hgl : (Nat.gcd q r : ℝ) * (Nat.lcm q r : ℝ) = (q : ℝ) * (r : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm q r
    have h1 : (1 : ℝ) / (Nat.lcm q r : ℝ) = (Nat.gcd q r : ℝ) / ((q : ℝ) * (r : ℝ)) := by
      field_simp [ne_of_gt hlcm_pos, ne_of_gt hq_pos, ne_of_gt hr_pos]
      linarith
    rw [h1]
    have h2q : (Q₀ : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (hdyadic q hq).1
    have h2r : (Q₀ : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (hdyadic r hr).1
    have hqr : (Q₀ : ℝ) ^ 2 ≤ 4 * ((q : ℝ) * (r : ℝ)) := by nlinarith
    have hg_nonneg : (0 : ℝ) ≤ (Nat.gcd q r : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hq_pos hr_pos) (sq_pos_of_pos hQ₀_pos)]
    nlinarith
  -- Step 2: ∑_{q, r ∈ Q'} gcd(q, r) = ∑_{d=1}^{Q₀} φ(d) * c(d)^2 ≤ Q₀ * ∑_{q ∈ Q'} τ(q)
  set c : ℕ → ℕ := fun d => (Q'.filter (fun q => d ∣ q)).card
  have hgcd_expand :
      ∑ q ∈ Q', ∑ r ∈ Q', (Nat.gcd q r : ℝ) =
        ∑ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ^ 2 := by
    have htot : ∀ q ∈ Q', ∀ r ∈ Q',
        (Nat.gcd q r : ℝ) =
          ∑ d ∈ Finset.Icc 1 Q₀,
            if (d ∣ q ∧ d ∣ r) then (Nat.totient d : ℝ) else 0 := by
      intro q hq r hr
      have hg_pos : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r (hQ'_pos q hq)
      have hsub_div : (Nat.gcd q r).divisors ⊆ Finset.Icc 1 Q₀ := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        rw [Finset.mem_Icc]
        refine ⟨Nat.pos_of_dvd_of_pos hd.1 hg_pos, ?_⟩
        exact le_trans (Nat.le_of_dvd (hQ'_pos q hq) (dvd_trans hd.1 (Nat.gcd_dvd_left q r)))
          (hdyadic q hq).2
      have heq_filt : (Finset.Icc 1 Q₀).filter (fun d => d ∣ q ∧ d ∣ r) = (Nat.gcd q r).divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd1, _⟩, hdq, hdr⟩
          exact ⟨Nat.dvd_gcd hdq hdr, Nat.ne_of_gt hg_pos⟩
        · rintro ⟨hdg, _⟩
          have hdq : d ∣ q := dvd_trans hdg (Nat.gcd_dvd_left q r)
          have hdr : d ∣ r := dvd_trans hdg (Nat.gcd_dvd_right q r)
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdg hg_pos,
            le_trans (Nat.le_of_dvd (hQ'_pos q hq) hdq) (hdyadic q hq).2⟩, hdq, hdr⟩
      rw [← Finset.sum_filter, heq_filt]
      exact_mod_cast (Nat.sum_totient (Nat.gcd q r)).symm
    calc ∑ q ∈ Q', ∑ r ∈ Q', (Nat.gcd q r : ℝ)
        = ∑ q ∈ Q', ∑ r ∈ Q', ∑ d ∈ Finset.Icc 1 Q₀,
            if (d ∣ q ∧ d ∣ r) then (Nat.totient d : ℝ) else 0 :=
          Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun r hr => htot q hq r hr))
      _ = ∑ q ∈ Q', ∑ d ∈ Finset.Icc 1 Q₀, ∑ r ∈ Q',
            if (d ∣ q ∧ d ∣ r) then (Nat.totient d : ℝ) else 0 :=
          Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
      _ = ∑ d ∈ Finset.Icc 1 Q₀, ∑ q ∈ Q', ∑ r ∈ Q',
            if (d ∣ q ∧ d ∣ r) then (Nat.totient d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          dsimp [c]
          rw [sq, Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => ?_))
          by_cases h1 : d ∣ q <;> by_cases h2 : d ∣ r <;> simp [h1, h2]
  have hstep2 :
      ∑ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ^ 2 ≤
        (Q₀ : ℝ) * ∑ q ∈ Q', (q.divisors.card : ℝ) := by
    have hphi_c : ∀ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ≤ (Q₀ : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd_pos : 0 < d := hd.1
      have hsubQ : Q'.filter (fun q => d ∣ q) ⊆ (Finset.Icc 1 Q₀).filter (fun q => d ∣ q) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_Icc.mpr ⟨hQ'_pos q hq.1, (hdyadic q hq.1).2⟩, hq.2⟩
      have hcd : c d ≤ Q₀ / d :=
        le_trans (Finset.card_le_card hsubQ) (card_multiples_Icc_le Q₀ d hd_pos)
      have hnat : Nat.totient d * c d ≤ Q₀ :=
        calc Nat.totient d * c d ≤ d * (Q₀ / d) := Nat.mul_le_mul (Nat.totient_le d) hcd
          _ ≤ Q₀ := Nat.mul_div_le Q₀ d
      exact_mod_cast hnat
    have hsum_c : ∑ d ∈ Finset.Icc 1 Q₀, (c d : ℝ) = ∑ q ∈ Q', (q.divisors.card : ℝ) := by
      calc ∑ d ∈ Finset.Icc 1 Q₀, (c d : ℝ)
          = ∑ d ∈ Finset.Icc 1 Q₀, ∑ q ∈ Q', if d ∣ q then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun d _ => ?_)
            dsimp [c]; rw [Finset.card_filter, Nat.cast_sum]; simp
        _ = ∑ q ∈ Q', ∑ d ∈ Finset.Icc 1 Q₀, if d ∣ q then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ q ∈ Q', (q.divisors.card : ℝ) := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hfilt : (Finset.Icc 1 Q₀).filter (fun d => d ∣ q) = q.divisors := by
              ext d
              simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
              constructor
              · rintro ⟨_, hdq⟩
                exact ⟨hdq, Nat.ne_of_gt (hQ'_pos q hq)⟩
              · rintro ⟨hdq, _⟩
                exact ⟨⟨Nat.pos_of_dvd_of_pos hdq (hQ'_pos q hq),
                  le_trans (Nat.le_of_dvd (hQ'_pos q hq) hdq) (hdyadic q hq).2⟩, hdq⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ∑ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ^ 2
        = ∑ d ∈ Finset.Icc 1 Q₀, ((Nat.totient d : ℝ) * (c d : ℝ)) * (c d : ℝ) := by
          refine Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ ∑ d ∈ Finset.Icc 1 Q₀, (Q₀ : ℝ) * (c d : ℝ) := by
          refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (hphi_c d hd) (by positivity))
      _ = (Q₀ : ℝ) * ∑ d ∈ Finset.Icc 1 Q₀, (c d : ℝ) := by rw [← Finset.mul_sum]
      _ = (Q₀ : ℝ) * ∑ q ∈ Q', (q.divisors.card : ℝ) := by rw [hsum_c]
  have hstep3 : ∑ q ∈ Q', (q.divisors.card : ℝ) ≤ (Q'.card : ℝ) * T := by
    calc ∑ q ∈ Q', (q.divisors.card : ℝ)
        ≤ ∑ _q ∈ Q', T := Finset.sum_le_sum (fun q hq => hT q hq)
      _ = (Q'.card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ)
      ≤ (4 / (Q₀ : ℝ) ^ 2) * ∑ q ∈ Q', ∑ r ∈ Q', (Nat.gcd q r : ℝ) := hstep1
    _ = (4 / (Q₀ : ℝ) ^ 2) * ∑ d ∈ Finset.Icc 1 Q₀, (Nat.totient d : ℝ) * (c d : ℝ) ^ 2 := by
        rw [hgcd_expand]
    _ ≤ (4 / (Q₀ : ℝ) ^ 2) * ((Q₀ : ℝ) * ∑ q ∈ Q', (q.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (4 / (Q₀ : ℝ) ^ 2) * ((Q₀ : ℝ) * ((Q'.card : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) (by positivity)
    _ = 4 * (Q'.card : ℝ) * T / (Q₀ : ℝ) := by
        field_simp [ne_of_gt hQ₀_pos]

/-- **Theorem 3 (Divisor-Truncated Single-Scale Footprint Lower Bound)**:
For any `Q ⊆ [⌈Q₀/2⌉, Q₀]`, any `Q' ⊆ Q` with `τ(q) ≤ T` (`T > 0`), and any arbitrary
(incoherent) residue assignment `a : ℕ → ℤ`, `periodicDensity Q a ≥ |Q'| / (4 Q₀ T)`. -/
theorem divisor_truncated_footprint {Q₀ : ℕ} (hQ₀ : 0 < Q₀) {Q Q' : Finset ℕ}
    (hsub : Q' ⊆ Q) (hdyadic : ∀ q ∈ Q, Q₀ ≤ 2 * q ∧ q ≤ Q₀)
    {T : ℝ} (hT_pos : 0 < T) (hT : ∀ q ∈ Q', (q.divisors.card : ℝ) ≤ T) (a : ℕ → ℤ) :
    (Q'.card : ℝ) / (4 * (Q₀ : ℝ) * T) ≤ periodicDensity Q a := by
  have hQ_pos : ∀ q ∈ Q, 0 < q := fun q hq => by have := (hdyadic q hq).1; omega
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  by_cases hne : Q'.Nonempty
  · have hcard_pos : (0 : ℝ) < (Q'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hsum_ge : (Q'.card : ℝ) / (Q₀ : ℝ) ≤ ∑ q ∈ Q', (1 : ℝ) / (q : ℝ) := by
      calc (Q'.card : ℝ) / (Q₀ : ℝ)
          = ∑ _q ∈ Q', (1 : ℝ) / (Q₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ q ∈ Q', (1 : ℝ) / (q : ℝ) := by
            refine Finset.sum_le_sum (fun q hq => ?_)
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hQ_pos q (hsub hq)
            have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (hdyadic q (hsub hq)).2
            exact one_div_le_one_div_of_le hq_pos hq_le
    have hCS := cauchy_schwarz_footprint hsub hQ_pos a
    have hUB := sum_inv_lcm_le hQ₀ (fun q hq => hdyadic q (hsub hq)) hT
    have hpd_nonneg : 0 ≤ periodicDensity Q a := by unfold periodicDensity; positivity
    have hsq : ((Q'.card : ℝ) / (Q₀ : ℝ)) ^ 2 ≤
        periodicDensity Q a * (4 * (Q'.card : ℝ) * T / (Q₀ : ℝ)) :=
      calc ((Q'.card : ℝ) / (Q₀ : ℝ)) ^ 2
          ≤ (∑ q ∈ Q', (1 : ℝ) / (q : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [div_nonneg (le_of_lt hcard_pos) (le_of_lt hQ₀_pos)]) hsum_ge
        _ ≤ periodicDensity Q a * (∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ)) := hCS
        _ ≤ periodicDensity Q a * (4 * (Q'.card : ℝ) * T / (Q₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hUB hpd_nonneg
    have hden_pos : 0 < 4 * (Q₀ : ℝ) * T := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul : (Q'.card : ℝ) * (Q'.card : ℝ) ≤
        (Q'.card : ℝ) * (periodicDensity Q a * (4 * (Q₀ : ℝ) * T)) := by
      have h1 := mul_le_mul_of_nonneg_right hsq (le_of_lt (sq_pos_of_pos hQ₀_pos))
      have hL : ((Q'.card : ℝ) / (Q₀ : ℝ)) ^ 2 * (Q₀ : ℝ) ^ 2 = (Q'.card : ℝ) * (Q'.card : ℝ) := by
        field_simp [ne_of_gt hQ₀_pos]
      have hR : periodicDensity Q a * (4 * (Q'.card : ℝ) * T / (Q₀ : ℝ)) * (Q₀ : ℝ) ^ 2 =
          (Q'.card : ℝ) * (periodicDensity Q a * (4 * (Q₀ : ℝ) * T)) := by
        field_simp [ne_of_gt hQ₀_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hcard_pos
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero, zero_div]
    unfold periodicDensity; positivity

/- ### Part 5: Theorem 4 — Explicit Unconditional Density-Only Lower Bound -/

/-- Elementary divisor sum bound: `∑_{q=1}^{Q₀} τ(q) ≤ Q₀ * H_{Q₀}`. -/
lemma sum_divisors_le_harmonic (Q₀ : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q₀, (q.divisors.card : ℝ) ≤ (Q₀ : ℝ) * harmonic Q₀ := by
  unfold harmonic
  rw [Finset.mul_sum]
  calc ∑ q ∈ Finset.Icc 1 Q₀, (q.divisors.card : ℝ)
      = ∑ q ∈ Finset.Icc 1 Q₀, ∑ d ∈ Finset.Icc 1 Q₀, if d ∣ q then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Finset.mem_Icc] at hq
        have hfilt : (Finset.Icc 1 Q₀).filter (fun d => d ∣ q) = q.divisors := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hdq⟩; exact ⟨hdq, Nat.ne_of_gt hq.1⟩
          · rintro ⟨hdq, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq.1, le_trans (Nat.le_of_dvd hq.1 hdq) hq.2⟩, hdq⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ d ∈ Finset.Icc 1 Q₀, ∑ q ∈ Finset.Icc 1 Q₀, if d ∣ q then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 Q₀, (Q₀ : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        rw [Finset.mem_Icc] at hd
        have hd_pos : 0 < d := hd.1
        have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle : (((Finset.Icc 1 Q₀).filter (fun q => d ∣ q)).card : ℝ) ≤ ((Q₀ / d : ℕ) : ℝ) := by
          exact_mod_cast card_multiples_Icc_le Q₀ d hd_pos
        have hdiv : ((Q₀ / d : ℕ) : ℝ) ≤ (Q₀ : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_rpos]
          exact_mod_cast Nat.div_mul_le_self Q₀ d
        calc (((Finset.Icc 1 Q₀).filter (fun q => d ∣ q)).card : ℝ)
            ≤ (Q₀ : ℝ) / (d : ℝ) := le_trans hle hdiv
          _ = (Q₀ : ℝ) * ((1 : ℝ) / (d : ℝ)) := by ring

lemma harmonic_pos {Q₀ : ℕ} (hQ₀ : 0 < Q₀) : 0 < harmonic Q₀ := by
  unfold harmonic
  refine Finset.sum_pos (fun d hd => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ₀⟩⟩
  rw [Finset.mem_Icc] at hd
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
  positivity

/-- Standard harmonic upper bound: `H_n ≤ log n + 1` for all `n ≥ 1`. -/
lemma harmonic_le_log_add_one {n : ℕ} (hn : 0 < n) :
    harmonic n ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      unfold harmonic
      simp [Real.log_one]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have hih := ih hk
      have hsplit : harmonic (k + 2) = harmonic (k + 1) + (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        unfold harmonic
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hsplit]
      have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
        have heq : 1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
          ring
        linarith
      rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hstep
      linarith

/-- **Theorem 4a (Explicit Non-Asymptotic Density-Only Lower Bound — Harmonic Form)**:
For every `Q₀ ≥ 1`, every nonempty `Q ⊆ [⌈Q₀/2⌉, Q₀]` with `δ = |Q|/Q₀`, and every
completely arbitrary (incoherent) `a : ℕ → ℤ`,
`periodicDensity Q a ≥ (|Q|/Q₀)^2 / (16 * H_{Q₀})`. -/
theorem single_scale_footprint_harmonic {Q₀ : ℕ} (hQ₀ : 0 < Q₀) {Q : Finset ℕ}
    (hne : Q.Nonempty) (hdyadic : ∀ q ∈ Q, Q₀ ≤ 2 * q ∧ q ≤ Q₀) (a : ℕ → ℤ) :
    ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * harmonic Q₀) ≤ periodicDensity Q a := by
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hH_pos : 0 < harmonic Q₀ := harmonic_pos hQ₀
  set T : ℝ := 2 * (Q₀ : ℝ) * harmonic Q₀ / (Q.card : ℝ)
  have hT_pos : 0 < T := by positivity
  set Q' := Q.filter (fun q => (q.divisors.card : ℝ) ≤ T)
  set Qbad := Q.filter (fun q => ¬((q.divisors.card : ℝ) ≤ T))
  have hpart : (Q'.card : ℝ) + (Qbad.card : ℝ) = (Q.card : ℝ) := by
    have hnat : Q'.card + Qbad.card = Q.card := by
      dsimp [Q', Qbad]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have hsum1 : ∀ q ∈ Q, (if (q.divisors.card : ℝ) ≤ T then 1 else 0) +
          (if ¬((q.divisors.card : ℝ) ≤ T) then 1 else 0) = 1 := fun q _ => by
        by_cases h : (q.divisors.card : ℝ) ≤ T <;> simp [h]
      rw [Finset.sum_congr rfl hsum1, Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  have hQbad_sub : Qbad ⊆ Finset.Icc 1 Q₀ := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    rw [Finset.mem_Icc]
    have h1 := (hdyadic q hqQ).1
    exact ⟨by omega, (hdyadic q hqQ).2⟩
  have hmarkov : (Qbad.card : ℝ) * T ≤ (Q₀ : ℝ) * harmonic Q₀ := by
    calc (Qbad.card : ℝ) * T
        = ∑ _q ∈ Qbad, T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Qbad, (q.divisors.card : ℝ) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hgt : ¬((q.divisors.card : ℝ) ≤ T) := (Finset.mem_filter.mp hq).2
          linarith
      _ ≤ ∑ q ∈ Finset.Icc 1 Q₀, (q.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hQbad_sub (fun _ _ _ => by positivity)
      _ ≤ (Q₀ : ℝ) * harmonic Q₀ := sum_divisors_le_harmonic Q₀
  have hbad_le : (Qbad.card : ℝ) ≤ (Q.card : ℝ) / 2 := by
    have hT_eq : (Q₀ : ℝ) * harmonic Q₀ = ((Q.card : ℝ) / 2) * T := by
      dsimp [T]
      field_simp [ne_of_gt hcard_pos]
    rw [hT_eq] at hmarkov
    exact le_of_mul_le_mul_right hmarkov hT_pos
  have hQ'_ge : (Q.card : ℝ) / 2 ≤ (Q'.card : ℝ) := by linarith
  have hthm3 := divisor_truncated_footprint hQ₀ (Finset.filter_subset _ _) hdyadic hT_pos
    (fun q hq => (Finset.mem_filter.mp hq).2) a
  calc ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * harmonic Q₀)
      = ((Q.card : ℝ) / 2) / (4 * (Q₀ : ℝ) * T) := by
        dsimp [T]
        field_simp [ne_of_gt hQ₀_pos, ne_of_gt hcard_pos, ne_of_gt hH_pos]
        ring
    _ ≤ (Q'.card : ℝ) / (4 * (Q₀ : ℝ) * T) :=
        div_le_div_of_nonneg_right hQ'_ge (by positivity)
    _ ≤ periodicDensity Q a := hthm3

/-- **Theorem 4b (Logarithmic Form)**:
`periodicDensity Q a ≥ (|Q|/Q₀)^2 / (16 * (log Q₀ + 1))` for all `Q₀ ≥ 1` and arbitrary `a`. -/
theorem single_scale_footprint_log {Q₀ : ℕ} (hQ₀ : 0 < Q₀) {Q : Finset ℕ}
    (hne : Q.Nonempty) (hdyadic : ∀ q ∈ Q, Q₀ ≤ 2 * q ∧ q ≤ Q₀) (a : ℕ → ℤ) :
    ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * (Real.log (Q₀ : ℝ) + 1)) ≤ periodicDensity Q a := by
  have hH_pos : 0 < harmonic Q₀ := harmonic_pos hQ₀
  have hH_le : harmonic Q₀ ≤ Real.log (Q₀ : ℝ) + 1 := harmonic_le_log_add_one hQ₀
  have h1 := single_scale_footprint_harmonic hQ₀ hne hdyadic a
  have hnum_nonneg : 0 ≤ ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 := by positivity
  calc ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * (Real.log (Q₀ : ℝ) + 1))
      ≤ ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * harmonic Q₀) := by
        exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by linarith)
    _ ≤ periodicDensity Q a := h1

/- ### Part 6: Theorem 5 — Bridge to the Delayed Sieve Predicate of Erdős #25 -/

/-- Above `max(Q)`, the delayed sieve set `delayedSiftedSet Q a` coincides identically with
the complement of the periodic congruence union `⋃_{q ∈ Q} [a q]_q`. -/
theorem delayedSiftedSet_eq_eventually (Q : Finset ℕ) (a : ℕ → ℤ) {x : ℕ}
    (hx : Q.sup id ≤ x) :
    x ∈ delayedSiftedSet Q a ↔ ¬∃ q ∈ Q, (x : ℤ) ≡ a q [ZMOD (q : ℤ)] := by
  unfold delayedSiftedSet
  simp only [Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h q hq hmod
    have hqx : q ≤ x := le_trans (Finset.le_sup (f := id) hq) hx
    rcases h q hq with hlt | hne
    · have : x < q := by exact_mod_cast hlt
      omega
    · exact hne hmod
  · intro h q hq
    exact Or.inr (h q hq)

/-- Headline bundle combining all five mechanically verified theorems for Erdős Problem #25. -/
theorem erdos_25_all_headline :
    (∀ (Q : Finset ℕ) (_hQ : ∀ q ∈ Q, 0 < q) (a : ℕ → ℤ) (k : ℕ),
      (∑ x ∈ Finset.range (lcmAll Q), (mult Q a x : ℝ) ^ k) / (lcmAll Q : ℝ) ≤
        (∑ x ∈ Finset.range (lcmAll Q), (mult Q (fun _ => 0) x : ℝ) ^ k) / (lcmAll Q : ℝ)) ∧
    (∀ (Q' Q : Finset ℕ) (_hsub : Q' ⊆ Q) (_hQ : ∀ q ∈ Q, 0 < q) (a : ℕ → ℤ),
      (∑ q ∈ Q', (1 : ℝ) / (q : ℝ)) ^ 2 ≤
        periodicDensity Q a * (∑ q ∈ Q', ∑ r ∈ Q', (1 : ℝ) / (Nat.lcm q r : ℝ))) ∧
    (∀ (Q₀ : ℕ) (_hQ₀ : 0 < Q₀) (Q Q' : Finset ℕ) (_hsub : Q' ⊆ Q)
      (_hdyadic : ∀ q ∈ Q, Q₀ ≤ 2 * q ∧ q ≤ Q₀) (T : ℝ) (_hT_pos : 0 < T)
      (_hT : ∀ q ∈ Q', (q.divisors.card : ℝ) ≤ T) (a : ℕ → ℤ),
      (Q'.card : ℝ) / (4 * (Q₀ : ℝ) * T) ≤ periodicDensity Q a) ∧
    (∀ (Q₀ : ℕ) (_hQ₀ : 0 < Q₀) (Q : Finset ℕ) (_hne : Q.Nonempty)
      (_hdyadic : ∀ q ∈ Q, Q₀ ≤ 2 * q ∧ q ≤ Q₀) (a : ℕ → ℤ),
      ((Q.card : ℝ) / (Q₀ : ℝ)) ^ 2 / (16 * (Real.log (Q₀ : ℝ) + 1)) ≤ periodicDensity Q a) ∧
    (∀ (Q : Finset ℕ) (a : ℕ → ℤ) (x : ℕ) (_hx : Q.sup id ≤ x),
      x ∈ delayedSiftedSet Q a ↔ ¬∃ q ∈ Q, (x : ℤ) ≡ a q [ZMOD (q : ℤ)]) :=
  ⟨fun _ hQ a k => moment_domination hQ a k,
   fun _ _ hsub hQ a => cauchy_schwarz_footprint hsub hQ a,
   fun _ hQ₀ _ _ hsub hdyadic _ hT_pos hT a =>
     divisor_truncated_footprint hQ₀ hsub hdyadic hT_pos hT a,
   fun _ hQ₀ _ hne hdyadic a => single_scale_footprint_log hQ₀ hne hdyadic a,
   fun Q a _ hx => delayedSiftedSet_eq_eventually Q a hx⟩

end Erdos25Footprint
