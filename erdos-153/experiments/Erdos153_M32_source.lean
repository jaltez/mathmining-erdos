import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lean 4 Universal Lower Bound and Endpoint-Shell Inequalities for Erdős Problem #153

Everything in this file is stated for the *exact* objective of
`FormalConjectures/ErdosProblems/153.lean` (namespace `Erdos153`, definition `f`): for a finite
Sidon set `A ⊆ ℕ` with `A + A = {s₁ < ⋯ < s_t}`, `t = |A|(|A|+1)/2`,
`Q A = (1/t) ∑_{1 ≤ i < t} (s_{i+1} - s_i)²` and `f n = ⨅ Q A` over Sidon sets of size `n`.
Section 6 copies the upstream definitions verbatim (namespace `Erdos153Upstream`) and proves
`Erdos153Upstream.f = Erdos153Quantitative.f`, so every headline theorem transfers to the
upstream constant. The proof uses zero weak limits, zero measure theory and zero compactness:
pure elementary finite sums. Every numerical certificate is checked by the Lean 4 kernel
(`decide`, no `native_decide`).

## Main results (all with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`)

* `erdos_153_universal_ge_25_explicit` : every Sidon `A` with `|A| ≥ 10^32` satisfies `25 ≤ Q A`.
* `erdos_153_universal_ge_25`           : `∀ᶠ n in atTop, 25 ≤ f n` (hence `liminf f ≥ 25`).
* `two_endpoint_shell_bound`            : exact finite-`n` two-endpoint shell inequality.
* `dyadic_two_endpoint_bound`, `bounded_endpoint_density_log_lower`,
  `sqrt_log_endpoint_density_lower`     : `Ω(log n / M²)` (resp. `Ω(log log n)`) lower bounds
                                          under a dyadic endpoint-density hypothesis, at any diameter.
* `erdos_153_all_headline`              : the conjunction of the four families above.

## Attribution of the mathematical ingredients (none is claimed as new here)

* Clipped-gap Cauchy–Schwarz on disjoint intervals (`gap_overlap_sum`, `interval_overlap_sq_lower`,
  `sum_overlap_disjoint_le`, Node 1.1–1.2) and the sliding-window `L²` identity
  (`sliding_window_l2`, Node 2.2) are the discrete inequalities published by itsfinidi
  (erdosproblemaday.com/submission/zzdge4, Lemmas 2.1–2.2, 2026-12-20).
* The two-endpoint dyadic consequences (Node 1.3–1.4) are a Lean-formalized, any-diameter
  generalization of itsfinidi's Theorem 3; the weak-limit profile bound of C. Davis + Codex is the
  continuous analogue.
* The 4-site lag correlation `P_E(h) ≤ 4 P_S(h)`, `h ≤ 3` (`four_site_lag_le`, Node 2.3), is the
  device of Tsoukalas et al. (arXiv:2605.22763, proof of Erdős #152), and the Schur-test
  combination (Nodes 2.4–2.5) is the method of J. S. Prieto (erdosproblemaday.com/submission/yxb9hh,
  `liminf f ≥ 30.14`, prose + Python, no Lean) with a coarser 32-bin kernel; the constant `25.04`
  certified here is therefore *weaker* than those prose bounds. The contribution of this file is
  the first fully machine-checked (kernel-verified) universal lower bound for #153 and an explicit
  finite-`n` threshold, not a new constant.
-/

open scoped Pointwise Classical
open Finset Filter
namespace Erdos153Quantitative

/-! ## Section 1: Exact Definitions Matching Upstream `Erdos153` & Basic Sidon Combinatorics -/

/-- Exact Sidon predicate matching `FormalConjecturesForMathlib.Combinatorics.Basic.IsSidon`. -/
def IsSidon (A : Set ℕ) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- Ordered enumeration of `S : Finset ℕ` as a function `Fin S.card → ℕ`. -/
noncomputable def sortedVal (S : Finset ℕ) (i : Fin S.card) : ℕ :=
  (S.orderIsoOfFin rfl i : ℕ)

lemma sortedVal_strictMono (S : Finset ℕ) : StrictMono (sortedVal S) := by
  intro i j hij
  exact (S.orderIsoOfFin rfl).strictMono hij

lemma sortedVal_mem (S : Finset ℕ) (i : Fin S.card) : sortedVal S i ∈ S :=
  (S.orderIsoOfFin rfl i).2

lemma sortedVal_injective (S : Finset ℕ) : Function.Injective (sortedVal S) :=
  (sortedVal_strictMono S).injective

lemma sortedVal_zero_eq_min' {S : Finset ℕ} (hS : S.Nonempty) :
    sortedVal S ⟨0, hS.card_pos⟩ = S.min' hS := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨S.min' hS, S.min'_mem hS⟩
    have h0 : (⟨0, hS.card_pos⟩ : Fin S.card) ≤ i := Nat.zero_le _
    have hle : sortedVal S ⟨0, hS.card_pos⟩ ≤ sortedVal S i := (sortedVal_strictMono S).monotone h0
    have heq : sortedVal S i = S.min' hS := congrArg Subtype.val hi
    linarith
  · exact S.min'_le _ (sortedVal_mem S _)

lemma sortedVal_last_eq_max' {S : Finset ℕ} (hS : S.Nonempty) :
    sortedVal S ⟨S.card - 1, Nat.sub_lt hS.card_pos Nat.one_pos⟩ = S.max' hS := by
  apply le_antisymm
  · exact S.le_max' _ (sortedVal_mem S _)
  · obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨S.max' hS, S.max'_mem hS⟩
    have hlast : i ≤ ⟨S.card - 1, Nat.sub_lt hS.card_pos Nat.one_pos⟩ := Nat.le_sub_one_of_lt i.2
    have hle : sortedVal S i ≤ sortedVal S ⟨S.card - 1, Nat.sub_lt hS.card_pos Nat.one_pos⟩ :=
      (sortedVal_strictMono S).monotone hlast
    have heq : sortedVal S i = S.max' hS := congrArg Subtype.val hi
    linarith

/-- Squared consecutive gap sum of `S : Finset ℕ`, indexed on `range (S.card - 1)`. -/
noncomputable def gapSqSum (S : Finset ℕ) : ℝ :=
  ∑ r ∈ Finset.range (S.card - 1),
    if h : r + 1 < S.card then
      ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ) ^ 2
    else 0

/-- Exact mean squared consecutive gap matching `FormalConjectures/ErdosProblems/153.lean`. -/
noncomputable def Q (A : Finset ℕ) : ℝ :=
  let s := (A + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 (A + A).card,
    ((s ⟨i.1, i.2.2⟩ - s ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2.2⟩ : ℕ) : ℝ) ^ 2) /
    ((A + A).card : ℝ)

/-- Exact infimum function `f n` matching `FormalConjectures/ErdosProblems/153.lean`. -/
noncomputable def f (n : ℕ) : ℝ :=
  ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)}, Q A.1

lemma Q_eq_gapSqSum_div (A : Finset ℕ) : Q A = gapSqSum (A + A) / ((A + A).card : ℝ) := by
  unfold Q gapSqSum
  dsimp only
  congr 1
  let S := A + A
  refine Finset.sum_bij (fun (i : Set.Ico 1 S.card) _ => i.1 - 1) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_range]
    have h1 := i.2.1; have h2 := i.2.2; omega
  · intro i _ j _ hij
    apply Subtype.ext
    have hi := i.2.1; have hj := j.2.1; omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨⟨r + 1, ⟨by omega, by omega⟩⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro i _
    have h1 := i.2.1; have h2 := i.2.2
    have hlt : i.1 - 1 + 1 < (A + A).card := by omega
    rw [dif_pos hlt]
    have hidx : (⟨i.1 - 1 + 1, hlt⟩ : Fin (A + A).card) = ⟨i.1, h2⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    rfl

lemma Q_nonneg (A : Finset ℕ) : 0 ≤ Q A := by
  rw [Q_eq_gapSqSum_div]
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro r _
    split_ifs <;> positivity
  · positivity

/-- For every `n`, the geometric set `{3^k | k < n}` is a Sidon set of cardinality `n`. -/
lemma exists_sidon_of_card (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ IsSidon (A : Set ℕ) := by
  refine ⟨(Finset.range n).image (fun k => 3 ^ k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a b hab
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) hab
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with ⟨a, _, rfl⟩
    rcases hj₁ with ⟨c, _, rfl⟩
    rcases hi₂ with ⟨b, _, rfl⟩
    rcases hj₂ with ⟨d, _, rfl⟩
    have key : ∀ u v x y : ℕ, u ≤ v → x ≤ y → 3 ^ u + 3 ^ v = 3 ^ x + 3 ^ y → u = x ∧ v = y := by
      intro u v x y huv hxy h
      have hv_eq : v = y := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : 3 ^ u ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) huv
          have h2 : 3 ^ (v + 1) ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hlt
          have h3 : 3 * 3 ^ v ≤ 3 ^ y := by rw [mul_comm, ← Nat.pow_succ]; exact h2
          have h4 : 0 < 3 ^ v := by positivity
          have hlt_sum : 3 ^ u + 3 ^ v < 3 ^ x + 3 ^ y := calc
            3 ^ u + 3 ^ v ≤ 3 ^ v + 3 ^ v := Nat.add_le_add_right h1 _
            _ < 3 * 3 ^ v := by omega
            _ ≤ 3 ^ y := h3
            _ ≤ 3 ^ x + 3 ^ y := Nat.le_add_left _ _
          exact absurd h (ne_of_lt hlt_sum)
        · have h1 : 3 ^ x ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
          have h2 : 3 ^ (y + 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by norm_num) hgt
          have h3 : 3 * 3 ^ y ≤ 3 ^ v := by rw [mul_comm, ← Nat.pow_succ]; exact h2
          have h4 : 0 < 3 ^ y := by positivity
          have hlt_sum : 3 ^ x + 3 ^ y < 3 ^ u + 3 ^ v := calc
            3 ^ x + 3 ^ y ≤ 3 ^ y + 3 ^ y := Nat.add_le_add_right h1 _
            _ < 3 * 3 ^ y := by omega
            _ ≤ 3 ^ v := h3
            _ ≤ 3 ^ u + 3 ^ v := Nat.le_add_left _ _
          exact absurd h.symm (ne_of_lt hlt_sum)
      subst hv_eq
      have hu_eq : 3 ^ u = 3 ^ x := by omega
      exact ⟨Nat.pow_right_injective (by norm_num : 2 ≤ 3) hu_eq, rfl⟩
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · obtain ⟨rfl, rfl⟩ := key a b c d hab hcd heq; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key a b d c hab hdc (by omega); exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key b a c d hba hcd (by omega); exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := key b a d c hba hdc (by omega); exact Or.inl ⟨rfl, rfl⟩

/-- Exact count of ordered pairs `(a, b) ∈ B × B` with `a < b` vs `a ≤ b`. -/
lemma card_pairs_lt_and_le (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p => p.1 < p.2)).card + B.card = B.card * B.card ∧
    2 * ((B ×ˢ B).filter (fun p => p.1 ≤ p.2)).card = B.card * (B.card + 1) := by
  let U_lt := (B ×ˢ B).filter (fun p => p.1 < p.2)
  let U_gt := (B ×ˢ B).filter (fun p => p.2 < p.1)
  let U_eq := (B ×ˢ B).filter (fun p => p.1 = p.2)
  let U_le := (B ×ˢ B).filter (fun p => p.1 ≤ p.2)
  have hU_eq : U_eq.card = B.card := by
    have : U_eq = B.image (fun a => (a, a)) := by
      ext ⟨a, b⟩; simp [U_eq]; aesop
    rw [this, Finset.card_image_of_injective]
    intro a b h; exact (Prod.mk.inj h).1
  have hswap : U_lt.card = U_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [U_lt, U_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [U_lt, U_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hdisj1 : Disjoint U_lt U_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [U_lt, U_gt, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (U_lt ∪ U_gt) U_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [U_lt, U_gt, U_eq, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : (U_lt ∪ U_gt) ∪ U_eq = B ×ˢ B := by
    ext ⟨a, b⟩
    simp only [U_lt, U_gt, U_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have hpart : U_lt.card + U_gt.card + U_eq.card = B.card * B.card := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        hunion, Finset.card_product]
  have hU_le : U_le.card = U_lt.card + U_eq.card := by
    have hdisj : Disjoint U_lt U_eq := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [U_lt, U_eq, Finset.mem_filter] at h1 h2; omega
    have hu : U_lt ∪ U_eq = U_le := by
      ext ⟨a, b⟩
      simp only [U_lt, U_eq, U_le, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, hle⟩; rcases lt_or_eq_of_le hle with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hmul : B.card * (B.card + 1) = B.card * B.card + B.card := by ring
  exact ⟨by change 2 * U_lt.card + B.card = B.card * B.card; omega,
         by change 2 * U_le.card = B.card * (B.card + 1); omega⟩

/-- Every finite set `B : Finset ℕ` satisfies `2 * (B + B).card ≤ B.card * (B.card + 1)`. -/
lemma card_add_self_le (B : Finset ℕ) : 2 * (B + B).card ≤ B.card * (B.card + 1) := by
  let U := (B ×ˢ B).filter (fun p => p.1 ≤ p.2)
  have hsub : B + B ⊆ U.image (fun p => p.1 + p.2) := by
    intro s hs
    rw [Finset.mem_add] at hs
    rcases hs with ⟨a, ha, b, hb, rfl⟩
    rw [Finset.mem_image]
    rcases le_total a b with hab | hba
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, add_comm b a⟩
  have hcard1 : (B + B).card ≤ U.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : 2 * U.card = B.card * (B.card + 1) := (card_pairs_lt_and_le B).2
  omega

/-- Exact cardinality of `A + A` for a finite Sidon set `A : Finset ℕ`. -/
lemma sidon_card_add (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) :
    2 * (A + A).card = A.card * (A.card + 1) := by
  let U := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  have hbij : (A + A).card = U.card := by
    have hEq : A + A = U.image (fun p => p.1 + p.2) := by
      ext s
      simp only [Finset.mem_add, Finset.mem_image, U, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases le_total a b with hab | hba
        · exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
        · exact ⟨(b, a), ⟨⟨hb, ha⟩, hba⟩, add_comm b a⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, _⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [hEq, Finset.card_image_of_injOn]
    intro p hp q hq heq
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases hA p.1 hp.1.1 q.1 hq.1.1 p.2 hp.1.2 q.2 hq.1.2 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact Prod.ext (by omega) (by omega)
  rw [hbij]
  exact (card_pairs_lt_and_le A).2

/-- Elementary difference-counting bound: for a Sidon set `A ⊆ [0, D]`, `|A|(|A|-1) ≤ 2 D`. -/
lemma sidon_diam_lower {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {D : ℕ}
    (hD : ∀ a ∈ A, a ≤ D) : A.card * (A.card - 1) ≤ 2 * D := by
  let U_lt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (U_lt : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    simp only [U_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    dsimp only at heq
    have hsum : p.2 + q.1 = q.2 + p.1 := by omega
    rcases hA p.2 hp.1.2 q.2 hq.1.2 q.1 hq.1.1 p.1 hp.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h2.symm h1
    · omega
  have himg : U_lt.image (fun p => p.2 - p.1) ⊆ Finset.Icc 1 D := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [U_lt, Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_Icc]
    have hb := hD b hab.1.2
    omega
  have hcard : U_lt.card ≤ D := by
    calc U_lt.card = (U_lt.image (fun p => p.2 - p.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 D).card := Finset.card_le_card himg
      _ = D := by simp
  have h2U : 2 * U_lt.card + A.card = A.card * A.card := (card_pairs_lt_and_le A).1
  cases hn : A.card with
  | zero => simp
  | succ m =>
    rw [hn] at h2U
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    change (m + 1) * m ≤ 2 * D
    omega

/-- Translation invariance of `sortedVal` under shifting every element of `S` by `+ c`. -/
lemma sortedVal_image_add (S : Finset ℕ) (c : ℕ) (hcard : (S.image (· + c)).card = S.card)
    (i : Fin S.card) :
    sortedVal (S.image (· + c)) ⟨i.1, by omega⟩ = sortedVal S i + c := by
  let S' := S.image (· + c)
  let e : Fin S.card ≃o S' :=
    { toFun := fun k => ⟨sortedVal S k + c, Finset.mem_image.mpr ⟨sortedVal S k, sortedVal_mem S k, rfl⟩⟩
      invFun := fun y =>
        let x := y.1 - c
        have hx : x ∈ S := by
          obtain ⟨a, ha, hac⟩ := Finset.mem_image.mp y.2
          have : x = a := by omega
          rwa [this]
        (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      left_inv := fun k => by
        dsimp only [sortedVal]
        have hsub : (S.orderIsoOfFin rfl k : ℕ) + c - c = (S.orderIsoOfFin rfl k : ℕ) := Nat.add_sub_cancel _ _
        have hsub' : (⟨(S.orderIsoOfFin rfl k : ℕ) + c - c, by rw [hsub]; exact (S.orderIsoOfFin rfl k).2⟩ : S) =
            S.orderIsoOfFin rfl k := Subtype.ext hsub
        rw [hsub']
        exact (S.orderIsoOfFin rfl).symm_apply_apply k
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only [sortedVal]
        obtain ⟨a, ha, hac⟩ := Finset.mem_image.mp y.2
        have hge : c ≤ y.1 := by omega
        have h1 : ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨y.1 - c, by
            have : y.1 - c = a := by omega
            rwa [this]⟩) : ℕ) = y.1 - c := by
          rw [OrderIso.apply_symm_apply]
        rw [h1]
        omega
      map_rel_iff' := fun {a b} => by
        change sortedVal S a + c ≤ sortedVal S b + c ↔ a ≤ b
        rw [Nat.add_le_add_iff_right]
        exact (sortedVal_strictMono S).le_iff_le }
  let e2 : Fin S'.card ≃o S' := (Fin.castOrderIso hcard).trans e
  have heq : S'.orderIsoOfFin rfl = e2 := Subsingleton.elim _ _
  have hi' : i.1 < S'.card := by rw [hcard]; exact i.2
  have hval := congrArg (fun fn => (fn ⟨i.1, hi'⟩ : ℕ)) heq
  simpa [sortedVal, e2, e] using hval

/-- Shifting a nonempty `A : Finset ℕ` by subtracting its minimum preserves cardinality,
Sidonicity, and `Q`, while placing `0` and `D = max A - min A` in the shifted set `A₀ ⊆ [0, D]`. -/
lemma sidon_shift_to_zero {A : Finset ℕ} (hne : A.Nonempty) (hA : IsSidon (A : Set ℕ)) :
    let a_min := A.min' hne
    let D := A.max' hne - a_min
    let A0 := A.image (fun a => a - a_min)
    A0.card = A.card ∧ IsSidon (A0 : Set ℕ) ∧ 0 ∈ A0 ∧ D ∈ A0 ∧
      (∀ a ∈ A0, a ≤ D) ∧ Q A0 = Q A := by
  intro a_min D A0
  have hle_min : ∀ a ∈ A, a_min ≤ a := fun a ha => A.min'_le a ha
  have hinj : Set.InjOn (fun a => a - a_min) (A : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hle_min a ha
    have h2 := hle_min b hb
    dsimp only at hab
    omega
  have hcard : A0.card = A.card := Finset.card_image_of_injOn hinj
  have hSid : IsSidon (A0 : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    simp only [A0, Finset.mem_coe, Finset.mem_image] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with ⟨a₁, ha₁, rfl⟩
    rcases hj₁ with ⟨b₁, hb₁, rfl⟩
    rcases hi₂ with ⟨a₂, ha₂, rfl⟩
    rcases hj₂ with ⟨b₂, hb₂, rfl⟩
    have := hle_min a₁ ha₁; have := hle_min b₁ hb₁; have := hle_min a₂ ha₂; have := hle_min b₂ hb₂
    rcases hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have h0 : 0 ∈ A0 := Finset.mem_image.mpr ⟨a_min, A.min'_mem hne, Nat.sub_self _⟩
  have hD : D ∈ A0 := Finset.mem_image.mpr ⟨A.max' hne, A.max'_mem hne, rfl⟩
  have hleD : ∀ a ∈ A0, a ≤ D := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    have := A.le_max' x hx
    omega
  have hsum_eq : A + A = (A0 + A0).image (· + 2 * a_min) := by
    ext s
    simp only [Finset.mem_add, Finset.mem_image, A0]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have := hle_min x hx; have := hle_min y hy
      refine ⟨(x - a_min) + (y - a_min), ⟨x - a_min, ⟨x, hx, rfl⟩, y - a_min, ⟨y, hy, rfl⟩, rfl⟩, by omega⟩
    · rintro ⟨t, ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have := hle_min x hx; have := hle_min y hy
      exact ⟨x, hx, y, hy, by omega⟩
  have hcard_S : (A + A).card = (A0 + A0).card := by
    rw [hsum_eq, Finset.card_image_of_injective]
    intro x y h; dsimp only at h; omega
  have hQ : Q A0 = Q A := by
    rw [Q_eq_gapSqSum_div, Q_eq_gapSqSum_div, hcard_S]
    congr 1
    unfold gapSqSum
    refine Finset.sum_congr (by rw [hcard_S]) ?_
    intro r _
    by_cases hlt : r + 1 < (A0 + A0).card
    · have hlt' : r + 1 < (A + A).card := by omega
      rw [dif_pos hlt, dif_pos hlt']
      have hcard_img : ((A0 + A0).image (· + 2 * a_min)).card = (A0 + A0).card := by
        rw [← hsum_eq, hcard_S]
      have h1 := sortedVal_image_add (A0 + A0) (2 * a_min) hcard_img ⟨r + 1, hlt⟩
      have h2 := sortedVal_image_add (A0 + A0) (2 * a_min) hcard_img ⟨r, Nat.lt_of_succ_lt hlt⟩
      have hsub1 : ∀ (T₁ T₂ : Finset ℕ) (hEq : T₁ = T₂) (k : ℕ) (hk₁ : k < T₁.card) (hk₂ : k < T₂.card),
          sortedVal T₁ ⟨k, hk₁⟩ = sortedVal T₂ ⟨k, hk₂⟩ := by
        rintro T₁ _ rfl k hk₁ hk₂; rfl
      have h1' : sortedVal (A + A) ⟨r + 1, hlt'⟩ = sortedVal (A0 + A0) ⟨r + 1, hlt⟩ + 2 * a_min := by
        rw [hsub1 (A + A) ((A0 + A0).image (· + 2 * a_min)) hsum_eq (r + 1) hlt' (by omega), h1]
      have h2' : sortedVal (A + A) ⟨r, Nat.lt_of_succ_lt hlt'⟩ = sortedVal (A0 + A0) ⟨r, Nat.lt_of_succ_lt hlt⟩ + 2 * a_min := by
        rw [hsub1 (A + A) ((A0 + A0).image (· + 2 * a_min)) hsum_eq r (Nat.lt_of_succ_lt hlt') (by omega), h2]
      rw [h1', h2']
      congr 2
      omega
    · have hlt' : ¬ (r + 1 < (A + A).card) := by omega
      rw [dif_neg hlt, dif_neg hlt']
  exact ⟨hcard, hSid, h0, hD, hleD, hQ⟩

/-! ## Section 2: Exact Finite-n Two-Endpoint Shell Inequality & Quantitative Divergence -/

/-- Overlap length of closed intervals `[a, b]` and `[u, v]` in `ℝ`. -/
def overlap (a b u v : ℝ) : ℝ := max 0 (min b v - max a u)

lemma overlap_nonneg (a b u v : ℝ) : 0 ≤ overlap a b u v := le_max_left _ _

lemma overlap_eq_clamp_sub {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    overlap a b u v = min (max b u) v - min (max a u) v := by
  unfold overlap
  rcases le_total b u with hbu | hub
  · have hau : a ≤ u := hab.trans hbu
    have h1 : max b u = u := max_eq_right hbu
    have h2 : max a u = u := max_eq_right hau
    have h3 : min b v ≤ u := (min_le_left b v).trans hbu
    rw [h1, h2, min_eq_left huv, sub_self, max_eq_left (by linarith)]
  · rcases le_total v a with hva | hav
    · have hvb : v ≤ b := hva.trans hab
      have h1 : max b u = b := max_eq_left hub
      have h2 : max a u = a := max_eq_left (huv.trans hva)
      have h3 : min b v = v := min_eq_right hvb
      rw [h1, h2, h3, min_eq_right hva, sub_self, max_eq_left (by linarith)]
    · have h1 : max b u = b := max_eq_left hub
      have h2 : min (max a u) v = max a u := min_eq_left (max_le hav huv)
      have hle : max a u ≤ min b v := max_le (le_min hab hav) (le_min hub huv)
      rw [h1, h2, max_eq_right (by linarith)]

lemma overlap_le_sub {a b u v : ℝ} (hab : a ≤ b) : overlap a b u v ≤ b - a := by
  unfold overlap
  apply max_le (by linarith)
  have h1 : min b v ≤ b := min_le_left _ _
  have h2 : a ≤ max a u := le_max_left _ _
  linarith

/-- For pairwise interior-disjoint intervals `[u k, v k]` (`v k ≤ u (k+1)`),
the sum of overlaps with `[a, b]` is at most the clamped span on `[u 0, v (m-1)]`. -/
lemma sum_overlap_disjoint_le {a b : ℝ} (hab : a ≤ b) :
    ∀ (m : ℕ) (u v : ℕ → ℝ),
      (∀ k < m, u k ≤ v k) →
      (∀ k, k + 1 < m → v k ≤ u (k + 1)) →
      ∑ k ∈ Finset.range m, overlap a b (u k) (v k) ≤
        if 0 < m then min (max b (u 0)) (v (m - 1)) - min (max a (u 0)) (v (m - 1)) else 0
  | 0, _, _, _, _ => by simp
  | m + 1, u, v, huv, hdisj => by
    rw [Finset.sum_range_succ, if_pos (Nat.succ_pos m)]
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact le_of_eq (overlap_eq_clamp_sub hab (huv 0 Nat.zero_lt_one))
    | succ k =>
      have ih := sum_overlap_disjoint_le hab (k + 1) u v
        (fun j hj => huv j (Nat.lt_succ_of_lt hj))
        (fun j hj => hdisj j (Nat.lt_succ_of_lt hj))
      rw [if_pos (Nat.succ_pos k)] at ih
      have hv_le : v k ≤ u (k + 1) := hdisj k (by omega)
      have huv_last : u (k + 1) ≤ v (k + 1) := huv (k + 1) (by omega)
      have hu0_le : u 0 ≤ v k := by
        clear ih hv_le huv_last
        suffices ∀ j ≤ k, u 0 ≤ v j from this k le_rfl
        intro j hj
        induction j with
        | zero => exact huv 0 (by omega)
        | succ r ihr =>
          have h1 := ihr (by omega)
          have h2 := hdisj r (by omega)
          have h3 := huv (r + 1) (by omega)
          linarith
      rw [overlap_eq_clamp_sub hab huv_last]
      simp only [Nat.add_sub_cancel] at ih ⊢
      -- Monotonicity of clamping: min(max(b, u0), vk) ≤ min(max(b, u_{k+1}), v_{k+1}) etc.
      -- Direct 1-line proof: since u0 ≤ vk ≤ u_{k+1} ≤ v_{k+1} and a ≤ b,
      -- (min(max(b,u0),vk) - min(max(a,u0),vk)) + (min(max(b,u_{k+1}),v_{k+1}) - min(max(a,u_{k+1}),v_{k+1}))
      -- ≤ min(max(b,u0),v_{k+1}) - min(max(a,u0),v_{k+1})!
      rcases le_total b (v k) with hbv | hvb
      · have hav : a ≤ v k := hab.trans hbv
        have hbu : b ≤ u (k + 1) := hbv.trans hv_le
        have hau : a ≤ u (k + 1) := hav.trans hv_le
        have hbv0 : max b (u 0) ≤ v k := max_le hbv hu0_le
        have hav0 : max a (u 0) ≤ v k := max_le hav hu0_le
        have hvk_v1 : v k ≤ v (k + 1) := hv_le.trans huv_last
        rw [max_eq_right hbu, max_eq_right hau, min_eq_left huv_last, sub_self, add_zero]
        rw [min_eq_left hbv0, min_eq_left hav0] at ih
        rw [min_eq_left (hbv0.trans hvk_v1), min_eq_left (hav0.trans hvk_v1)]
        linarith
      · have hbu0 : u 0 ≤ b := hu0_le.trans hvb
        have hvk_v1 : v k ≤ v (k + 1) := hv_le.trans huv_last
        rw [max_eq_left hbu0, min_eq_right hvb] at ih
        rcases le_total a (v k) with hav | hva
        · have hau1 : a ≤ u (k + 1) := hav.trans hv_le
          have hav0 : max a (u 0) ≤ v k := max_le hav hu0_le
          rw [min_eq_left hav0] at ih
          rw [max_eq_right hau1, min_eq_left huv_last, min_eq_left (hav0.trans hvk_v1), max_eq_left hbu0]
          rcases le_total b (u (k + 1)) with hbu1 | hu1b
          · rw [max_eq_right hbu1, min_eq_left huv_last]
            have : v k ≤ min b (v (k + 1)) := le_min hvb hvk_v1
            linarith
          · rw [max_eq_left hu1b]
            linarith
        · have hau0 : u 0 ≤ a := hu0_le.trans hva
          rw [max_eq_left hau0, min_eq_right hva, sub_self] at ih
          rw [max_eq_left hbu0, max_eq_left hau0]
          rcases le_total a (u (k + 1)) with hau1 | hu1a
          · have ha_v1 : a ≤ v (k + 1) := hau1.trans huv_last
            rw [max_eq_right hau1, min_eq_left huv_last, min_eq_left ha_v1]
            rcases le_total b (u (k + 1)) with hbu1 | hu1b
            · rw [max_eq_right hbu1, min_eq_left huv_last, min_eq_left (hbu1.trans huv_last)]
              linarith
            · rw [max_eq_left hu1b]
              linarith
          · have hu1b : u (k + 1) ≤ b := hu1a.trans hab
            rw [max_eq_left hu1a, max_eq_left hu1b]
            linarith

lemma sum_overlap_disjoint_le_sub {a b : ℝ} (hab : a ≤ b) {m : ℕ} {u v : ℕ → ℝ}
    (huv : ∀ k < m, u k ≤ v k) (hdisj : ∀ k, k + 1 < m → v k ≤ u (k + 1)) :
    ∑ k ∈ Finset.range m, overlap a b (u k) (v k) ≤ b - a := by
  have h := sum_overlap_disjoint_le hab m u v huv hdisj
  split_ifs at h with hm
  · have hu0_le : u 0 ≤ v (m - 1) := by
      have hm1 : m - 1 < m := Nat.sub_lt hm Nat.one_pos
      clear h
      suffices ∀ j < m, u 0 ≤ v j from this (m - 1) hm1
      intro j hj
      induction j with
      | zero => exact huv 0 hj
      | succ r ih =>
        have h1 := ih (Nat.lt_of_succ_lt hj)
        have h2 := hdisj r hj
        have h3 := huv (r + 1) hj
        linarith
    rw [← overlap_eq_clamp_sub hab hu0_le] at h
    exact h.trans (overlap_le_sub hab)
  · linarith

lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_cons_self _ _)
    have hs0 : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg (fun i hi => hg i (Finset.mem_cons_of_mem hi))
    have ih' := ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))
    nlinarith

/-- Exact telescoping identity: the overlaps of consecutive gaps of `S` with `[u, v]` sum to `v - u`. -/
lemma sum_overlap_gaps_eq {S : Finset ℕ} (hS : S.Nonempty) {u v : ℝ}
    (hu : (S.min' hS : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (S.max' hS : ℝ)) :
    ∑ r ∈ Finset.range (S.card - 1),
      (if h : r + 1 < S.card then
        overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) u v
      else 0) = v - u := by
  let c : ℕ → ℝ := fun r =>
    if h : r < S.card then min (max (sortedVal S ⟨r, h⟩ : ℝ) u) v else v
  have hterm : ∀ r ∈ Finset.range (S.card - 1),
      (if h : r + 1 < S.card then
        overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) u v
      else 0) = c (r + 1) - c r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hlt : r + 1 < S.card := by omega
    have hlt0 : r < S.card := Nat.lt_of_succ_lt hlt
    rw [dif_pos hlt]
    dsimp only [c]
    rw [dif_pos hlt, dif_pos hlt0]
    have hmono : (sortedVal S ⟨r, hlt0⟩ : ℝ) ≤ (sortedVal S ⟨r + 1, hlt⟩ : ℝ) := by
      exact_mod_cast (sortedVal_strictMono S).monotone (show (⟨r, hlt0⟩ : Fin S.card) ≤ ⟨r + 1, hlt⟩ by
        change r ≤ r + 1; omega)
    exact overlap_eq_clamp_sub hmono huv
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
  dsimp only [c]
  have hlast : S.card - 1 < S.card := Nat.sub_lt hS.card_pos Nat.one_pos
  rw [dif_pos hlast, dif_pos hS.card_pos]
  rw [sortedVal_last_eq_max' hS, sortedVal_zero_eq_min' hS]
  rw [max_eq_left (huv.trans hv), min_eq_right hv, max_eq_right hu, min_eq_left huv]

/-- Cauchy–Schwarz lower bound on the squared gap overlaps inside a single interval `[u, v]`. -/
lemma interval_overlap_sq_lower {S : Finset ℕ} (hS : S.Nonempty) {u v : ℝ}
    (hu : (S.min' hS : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (S.max' hS : ℝ)) :
    (v - u) ^ 2 / (((S.filter (fun s : ℕ => u < (s : ℝ) ∧ (s : ℝ) < v)).card : ℝ) + 1) ≤
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then
          overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) u v
        else 0) ^ 2 := by
  let g : ℕ → ℝ := fun r =>
    if h : r + 1 < S.card then
      overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) u v
    else 0
  let supp := (Finset.range (S.card - 1)).filter (fun r => 0 < g r)
  let S_int := S.filter (fun s : ℕ => u < (s : ℝ) ∧ (s : ℝ) < v)
  have hsupp_card : supp.card ≤ S_int.card + 1 := by
    let P : ℕ → Prop := fun r => if h : r < S.card then u < (sortedVal S ⟨r, h⟩ : ℝ) else False
    let supp_hi := supp.filter P
    let supp_lo := supp.filter (fun r => ¬ P r)
    have hdisj_hl : Disjoint supp_hi supp_lo :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_hl : supp_hi ∪ supp_lo = supp := by
      ext r; simp only [supp_hi, supp_lo, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hr => (em (P r)).elim (fun hp => Or.inl ⟨hr, hp⟩) (fun hp => Or.inr ⟨hr, hp⟩)⟩
    have hsplit : supp.card = supp_hi.card + supp_lo.card := by
      rw [← Finset.card_union_of_disjoint hdisj_hl, hunion_hl]
    have hlo_le : supp_lo.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro r₁ hr₁ r₂ hr₂
      simp only [supp_lo, supp, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have h1_lt : r₁ + 1 < S.card := by omega
      have h2_lt : r₂ + 1 < S.card := by omega
      have h1_lt0 : r₁ < S.card := Nat.lt_of_succ_lt h1_lt
      have h2_lt0 : r₂ < S.card := Nat.lt_of_succ_lt h2_lt
      have hg1 : 0 < overlap (sortedVal S ⟨r₁, h1_lt0⟩ : ℝ) (sortedVal S ⟨r₁ + 1, h1_lt⟩ : ℝ) u v := by
        simpa [g, dif_pos h1_lt] using hr₁.1.2
      have hg2 : 0 < overlap (sortedVal S ⟨r₂, h2_lt0⟩ : ℝ) (sortedVal S ⟨r₂ + 1, h2_lt⟩ : ℝ) u v := by
        simpa [g, dif_pos h2_lt] using hr₂.1.2
      have hs1_le : (sortedVal S ⟨r₁, h1_lt0⟩ : ℝ) ≤ u := by
        have hnot : ¬ P r₁ := hr₁.2; dsimp only [P] at hnot; rw [dif_pos h1_lt0] at hnot; linarith
      have hs2_le : (sortedVal S ⟨r₂, h2_lt0⟩ : ℝ) ≤ u := by
        have hnot : ¬ P r₂ := hr₂.2; dsimp only [P] at hnot; rw [dif_pos h2_lt0] at hnot; linarith
      have hs1_succ : u < (sortedVal S ⟨r₁ + 1, h1_lt⟩ : ℝ) := by
        unfold overlap at hg1
        have hpos : 0 < min (sortedVal S ⟨r₁ + 1, h1_lt⟩ : ℝ) v - max (sortedVal S ⟨r₁, h1_lt0⟩ : ℝ) u := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at hg1; linarith
        linarith [min_le_left (sortedVal S ⟨r₁ + 1, h1_lt⟩ : ℝ) v, le_max_right (sortedVal S ⟨r₁, h1_lt0⟩ : ℝ) u]
      have hs2_succ : u < (sortedVal S ⟨r₂ + 1, h2_lt⟩ : ℝ) := by
        unfold overlap at hg2
        have hpos : 0 < min (sortedVal S ⟨r₂ + 1, h2_lt⟩ : ℝ) v - max (sortedVal S ⟨r₂, h2_lt0⟩ : ℝ) u := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at hg2; linarith
        linarith [min_le_left (sortedVal S ⟨r₂ + 1, h2_lt⟩ : ℝ) v, le_max_right (sortedVal S ⟨r₂, h2_lt0⟩ : ℝ) u]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (⟨r₁ + 1, h1_lt⟩ : Fin S.card) ≤ ⟨r₂, h2_lt0⟩ := by change r₁ + 1 ≤ r₂; omega
        have hval : (sortedVal S ⟨r₁ + 1, h1_lt⟩ : ℝ) ≤ (sortedVal S ⟨r₂, h2_lt0⟩ : ℝ) := by
          exact_mod_cast (sortedVal_strictMono S).monotone hle
        linarith
      · have hle : (⟨r₂ + 1, h2_lt⟩ : Fin S.card) ≤ ⟨r₁, h1_lt0⟩ := by change r₂ + 1 ≤ r₁; omega
        have hval : (sortedVal S ⟨r₂ + 1, h2_lt⟩ : ℝ) ≤ (sortedVal S ⟨r₁, h1_lt0⟩ : ℝ) := by
          exact_mod_cast (sortedVal_strictMono S).monotone hle
        linarith
    have hhi_le : supp_hi.card ≤ S_int.card := by
      refine Finset.card_le_card_of_injOn
        (fun r => if h : r < S.card then sortedVal S ⟨r, h⟩ else 0) ?_ ?_
      · intro r hr
        simp only [supp_hi, supp, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
        have hlt : r + 1 < S.card := by omega
        have hlt0 : r < S.card := Nat.lt_of_succ_lt hlt
        dsimp only
        rw [dif_pos hlt0]
        simp only [S_int, Finset.mem_coe, Finset.mem_filter]
        refine ⟨sortedVal_mem S ⟨r, hlt0⟩, ?_, ?_⟩
        · have hp : P r := hr.2; dsimp only [P] at hp; rwa [dif_pos hlt0] at hp
        · have hg : 0 < overlap (sortedVal S ⟨r, hlt0⟩ : ℝ) (sortedVal S ⟨r + 1, hlt⟩ : ℝ) u v := by
            simpa [g, dif_pos hlt] using hr.1.2
          unfold overlap at hg
          have hpos : 0 < min (sortedVal S ⟨r + 1, hlt⟩ : ℝ) v - max (sortedVal S ⟨r, hlt0⟩ : ℝ) u := by
            by_contra hle; push Not at hle; rw [max_eq_left hle] at hg; linarith
          linarith [min_le_right (sortedVal S ⟨r + 1, hlt⟩ : ℝ) v, le_max_left (sortedVal S ⟨r, hlt0⟩ : ℝ) u]
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [supp_hi, supp, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have h1 : r₁ < S.card := by omega
        have h2 : r₂ < S.card := by omega
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        exact congrArg Fin.val (sortedVal_injective S (Nat.cast_injective heq))
    omega
  have hsum_eq : ∑ r ∈ supp, g r = v - u := by
    rw [← sum_overlap_gaps_eq hS hu huv hv]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro r hr hnot
    simp only [supp, Finset.mem_filter] at hnot
    have hnn : 0 ≤ g r := by dsimp [g]; split_ifs <;> [exact overlap_nonneg _ _ _ _; exact le_refl 0]
    have hle : g r ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hnot ⟨hr, hgt⟩
    linarith
  have hsq_sub : ∑ r ∈ supp, (g r) ^ 2 ≤ ∑ r ∈ Finset.range (S.card - 1), (g r) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcs : (v - u) ^ 2 ≤ (supp.card : ℝ) * ∑ r ∈ supp, (g r) ^ 2 := by
    rw [← hsum_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hden_pos : (0 : ℝ) < (S_int.card : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hcard_r : (supp.card : ℝ) ≤ (S_int.card : ℝ) + 1 := by exact_mod_cast hsupp_card
  have hsum_nn : 0 ≤ ∑ r ∈ supp, (g r) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc (v - u) ^ 2 ≤ (supp.card : ℝ) * ∑ r ∈ supp, (g r) ^ 2 := hcs
    _ ≤ ((S_int.card : ℝ) + 1) * ∑ r ∈ supp, (g r) ^ 2 := mul_le_mul_of_nonneg_right hcard_r hsum_nn
    _ ≤ ((S_int.card : ℝ) + 1) * ∑ r ∈ Finset.range (S.card - 1), (g r) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_sub (le_of_lt hden_pos)
    _ = (∑ r ∈ Finset.range (S.card - 1), (g r) ^ 2) * ((S_int.card : ℝ) + 1) := mul_comm _ _

/-- Left endpoint count `N_L(A, x) = |{a ∈ A | a - min A < x}|`. -/
noncomputable def leftCount (A : Finset ℕ) (hA : A.Nonempty) (x : ℝ) : ℕ :=
  (A.filter (fun a => ((a - A.min' hA : ℕ) : ℝ) < x)).card

/-- Right endpoint count `N_R(A, x) = |{a ∈ A | max A - a < x}|`. -/
noncomputable def rightCount (A : Finset ℕ) (hA : A.Nonempty) (x : ℝ) : ℕ :=
  (A.filter (fun a => ((A.max' hA - a : ℕ) : ℝ) < x)).card

/-- **Theorem 1A (Exact Finite-`n` Two-Endpoint Shell Inequality, zero error terms).** -/
theorem two_endpoint_shell_bound {A : Finset ℕ} (hne : A.Nonempty)
    {K : ℕ} (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx_mono : ∀ k < K, x k ≤ x (k + 1))
    (hxK : x K ≤ ((A.max' hne - A.min' hne : ℕ) : ℝ)) :
    ∑ k ∈ Finset.range K,
      ((x (k + 1) - x k) ^ 2 / (((leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1) +
       (x (k + 1) - x k) ^ 2 / (((rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1))
      ≤ gapSqSum (A + A) := by
  let a_min := A.min' hne
  let a_max := A.max' hne
  let D : ℕ := a_max - a_min
  let S := A + A
  have hS : S.Nonempty := hne.add hne
  have hminS : S.min' hS = 2 * a_min := by
    apply le_antisymm
    · exact S.min'_le _ (Finset.mem_add.mpr ⟨a_min, A.min'_mem hne, a_min, A.min'_mem hne, by omega⟩)
    · rcases Finset.mem_add.mp (S.min'_mem hS) with ⟨a, ha, b, hb, hab⟩
      have := A.min'_le a ha; have := A.min'_le b hb; omega
  have hmaxS : S.max' hS = 2 * a_max := by
    apply le_antisymm
    · rcases Finset.mem_add.mp (S.max'_mem hS) with ⟨a, ha, b, hb, hab⟩
      have := A.le_max' a ha; have := A.le_max' b hb; omega
    · exact S.le_max' _ (Finset.mem_add.mpr ⟨a_max, A.max'_mem hne, a_max, A.max'_mem hne, by omega⟩)
  have hmin_le_max : a_min ≤ a_max := A.min'_le _ (A.max'_mem hne)
  let u : ℕ → ℝ := fun j =>
    if j < K then (2 * a_min : ℝ) + x j else (2 * a_max : ℝ) - x (2 * K - j)
  let v : ℕ → ℝ := fun j =>
    if j < K then (2 * a_min : ℝ) + x (j + 1) else (2 * a_max : ℝ) - x (2 * K - 1 - j)
  have hx_nonneg : ∀ k ≤ K, 0 ≤ x k := by
    intro k hk
    induction k with
    | zero => linarith
    | succ r ih => linarith [ih (by omega), hx_mono r (by omega)]
  have hx_le_D : ∀ k ≤ K, x k ≤ (D : ℝ) := by
    intro k hk
    have hstep : ∀ d k, k + d = K → x k ≤ x K := by
      intro d
      induction d with
      | zero => intro k hd; simp at hd; rw [hd]
      | succ d ih =>
        intro k hd
        have h1 := hx_mono k (by omega)
        have h2 := ih (k + 1) (by omega)
        linarith
    exact (hstep (K - k) k (by omega)).trans hxK
  have h2D : (2 * a_min : ℝ) + 2 * (D : ℝ) = (2 * a_max : ℝ) := by
    have : 2 * a_min + 2 * D = 2 * a_max := by omega
    have hr : ((2 * a_min + 2 * D : ℕ) : ℝ) = ((2 * a_max : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hr; exact hr
  have huv : ∀ j < 2 * K, u j ≤ v j := by
    intro j hj
    dsimp only [u, v]
    split_ifs with h1
    · linarith [hx_mono j h1]
    · have hk : 2 * K - 1 - j < K := by omega
      have hidx : 2 * K - j = (2 * K - 1 - j) + 1 := by omega
      rw [hidx]
      linarith [hx_mono (2 * K - 1 - j) hk]
  have hdisj : ∀ j, j + 1 < 2 * K → v j ≤ u (j + 1) := by
    intro j hj
    dsimp only [u, v]
    split_ifs with h1 h2
    · exact le_refl _
    · have hjK : j + 1 = K := by omega
      have hidx : 2 * K - K = K := by omega
      rw [hjK, hidx]
      have hxK' : x K ≤ (D : ℝ) := hxK
      linarith
    · omega
    · have hidx : 2 * K - 1 - j = 2 * K - (j + 1) := by omega
      rw [hidx]
  have hgap_split :
      ∑ j ∈ Finset.range (2 * K),
        ∑ r ∈ Finset.range (S.card - 1),
          (if h : r + 1 < S.card then
            overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) (u j) (v j)
          else 0) ^ 2 ≤ gapSqSum S := by
    rw [Finset.sum_comm]
    unfold gapSqSum
    apply Finset.sum_le_sum
    intro r _
    by_cases hlt : r + 1 < S.card
    · simp only [dif_pos hlt]
      have hmono : sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ ≤ sortedVal S ⟨r + 1, hlt⟩ :=
        (sortedVal_strictMono S).monotone (show (⟨r, _⟩ : Fin S.card) ≤ ⟨r + 1, hlt⟩ by change r ≤ r + 1; omega)
      have hmono_r : (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ) ≤ (sortedVal S ⟨r + 1, hlt⟩ : ℝ) := by
        exact_mod_cast hmono
      have hsub_eq : ((sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℕ) : ℝ) =
          (sortedVal S ⟨r + 1, hlt⟩ : ℝ) - (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ) := Nat.cast_sub hmono
      rw [hsub_eq]
      calc ∑ j ∈ Finset.range (2 * K),
              (overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ) (sortedVal S ⟨r + 1, hlt⟩ : ℝ) (u j) (v j)) ^ 2
          ≤ (∑ j ∈ Finset.range (2 * K),
              overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ) (sortedVal S ⟨r + 1, hlt⟩ : ℝ) (u j) (v j)) ^ 2 :=
            sum_sq_le_sq_sum_nonneg _ _ (fun _ _ => overlap_nonneg _ _ _ _)
        _ ≤ ((sortedVal S ⟨r + 1, hlt⟩ : ℝ) - (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ)) ^ 2 := by
            apply sq_le_sq'
            · have hnn : 0 ≤ ∑ j ∈ Finset.range (2 * K),
                  overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ) (sortedVal S ⟨r + 1, hlt⟩ : ℝ) (u j) (v j) :=
                Finset.sum_nonneg (fun _ _ => overlap_nonneg _ _ _ _)
              linarith
            · exact sum_overlap_disjoint_le_sub hmono_r huv hdisj
    · simp [dif_neg hlt]
  have hsplit_2K :
      ∑ j ∈ Finset.range (2 * K),
        ((v j - u j) ^ 2 / (((S.filter (fun s : ℕ => u j < (s : ℝ) ∧ (s : ℝ) < v j)).card : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 * K),
        ∑ r ∈ Finset.range (S.card - 1),
          (if h : r + 1 < S.card then
            overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) (u j) (v j)
          else 0) ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    apply interval_overlap_sq_lower hS _ (huv j hj) _
    · rw [hminS]; push_cast
      dsimp only [u]
      split_ifs with h1
      · linarith [hx_nonneg j (by omega)]
      · linarith [hx_le_D (2 * K - j) (by omega), h2D]
    · rw [hmaxS]; push_cast
      dsimp only [v]
      split_ifs with h1
      · linarith [hx_le_D (j + 1) (by omega), h2D]
      · linarith [hx_nonneg (2 * K - 1 - j) (by omega)]
  have hleft_card : ∀ k < K,
      (S.filter (fun s : ℕ => u k < (s : ℝ) ∧ (s : ℝ) < v k)).card ≤
      leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 := by
    intro k hk
    let AL := A.filter (fun a => ((a - a_min : ℕ) : ℝ) < x (k + 1))
    have hsub : S.filter (fun s : ℕ => u k < (s : ℝ) ∧ (s : ℝ) < v k) ⊆ AL + AL := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_add.mp hs.1 with ⟨a, ha, b, hb, rfl⟩
      have hlt : ((a + b : ℕ) : ℝ) < (2 * a_min : ℝ) + x (k + 1) := by
        simpa [v, hk] using hs.2.2
      have ha_ge := A.min'_le a ha
      have hb_ge := A.min'_le b hb
      have h1 : (a - a_min) + (b - a_min) + 2 * a_min = a + b := by omega
      have h1r : ((a - a_min : ℕ) : ℝ) + ((b - a_min : ℕ) : ℝ) + (2 * a_min : ℝ) = ((a + b : ℕ) : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h1
        push_cast at this ⊢; linarith
      have ha_nn : (0 : ℝ) ≤ ((a - a_min : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ ((b - a_min : ℕ) : ℝ) := Nat.cast_nonneg _
      exact Finset.mem_add.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by linarith⟩,
        b, Finset.mem_filter.mpr ⟨hb, by linarith⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := card_add_self_le AL
    change _ ≤ AL.card * (AL.card + 1) / 2
    omega
  have hright_card : ∀ k < K,
      (S.filter (fun s : ℕ => u (2 * K - 1 - k) < (s : ℝ) ∧ (s : ℝ) < v (2 * K - 1 - k))).card ≤
      rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 := by
    intro k hk
    let AR := A.filter (fun a => ((a_max - a : ℕ) : ℝ) < x (k + 1))
    have hsub : S.filter (fun s : ℕ => u (2 * K - 1 - k) < (s : ℝ) ∧ (s : ℝ) < v (2 * K - 1 - k)) ⊆ AR + AR := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_add.mp hs.1 with ⟨a, ha, b, hb, rfl⟩
      have hj_not : ¬ (2 * K - 1 - k < K) := by omega
      have hidx : 2 * K - (2 * K - 1 - k) = k + 1 := by omega
      have hgt : (2 * a_max : ℝ) - x (k + 1) < ((a + b : ℕ) : ℝ) := by
        simpa [u, hj_not, hidx] using hs.2.1
      have ha_le := A.le_max' a ha
      have hb_le := A.le_max' b hb
      have h1 : (a_max - a) + (a_max - b) + (a + b) = 2 * a_max := by omega
      have h1r : ((a_max - a : ℕ) : ℝ) + ((a_max - b : ℕ) : ℝ) + ((a + b : ℕ) : ℝ) = (2 * a_max : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h1
        push_cast at this ⊢; linarith
      have ha_nn : (0 : ℝ) ≤ ((a_max - a : ℕ) : ℝ) := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ ((a_max - b : ℕ) : ℝ) := Nat.cast_nonneg _
      exact Finset.mem_add.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by linarith⟩,
        b, Finset.mem_filter.mpr ⟨hb, by linarith⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := card_add_self_le AR
    change _ ≤ AR.card * (AR.card + 1) / 2
    omega
  have hsum_2K_eq :
      ∑ j ∈ Finset.range (2 * K),
        ((v j - u j) ^ 2 / (((S.filter (fun s : ℕ => u j < (s : ℝ) ∧ (s : ℝ) < v j)).card : ℝ) + 1)) =
      ∑ k ∈ Finset.range K,
        ((v k - u k) ^ 2 / (((S.filter (fun s : ℕ => u k < (s : ℝ) ∧ (s : ℝ) < v k)).card : ℝ) + 1) +
         (v (2 * K - 1 - k) - u (2 * K - 1 - k)) ^ 2 /
           (((S.filter (fun s : ℕ => u (2 * K - 1 - k) < (s : ℝ) ∧ (s : ℝ) < v (2 * K - 1 - k))).card : ℝ) + 1)) := by
    rw [show 2 * K = K + K by omega, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨K - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      have hidx : K + K - 1 - (K - 1 - k) = K + k := by omega
      rw [hidx]
  have hfinal :
      ∑ k ∈ Finset.range K,
        ((x (k + 1) - x k) ^ 2 / (((leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1) +
         (x (k + 1) - x k) ^ 2 / (((rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 * K),
        ((v j - u j) ^ 2 / (((S.filter (fun s : ℕ => u j < (s : ℝ) ∧ (s : ℝ) < v j)).card : ℝ) + 1)) := by
    rw [hsum_2K_eq]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hL_width : v k - u k = x (k + 1) - x k := by simp [u, v, hk]
    have hR_width : v (2 * K - 1 - k) - u (2 * K - 1 - k) = x (k + 1) - x k := by
      have hnot : ¬ (2 * K - 1 - k < K) := by omega
      have h1 : 2 * K - 1 - (2 * K - 1 - k) = k := by omega
      have h2 : 2 * K - (2 * K - 1 - k) = k + 1 := by omega
      simp [u, v, hnot, h1, h2]
    rw [hL_width, hR_width]
    apply add_le_add
    · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      have hc : ((S.filter (fun s : ℕ => u k < (s : ℝ) ∧ (s : ℝ) < v k)).card : ℝ) ≤
          ((leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hleft_card k hk
      linarith
    · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      have hc : ((S.filter (fun s : ℕ => u (2 * K - 1 - k) < (s : ℝ) ∧ (s : ℝ) < v (2 * K - 1 - k))).card : ℝ) ≤
          ((rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hright_card k hk
      linarith
  exact hfinal.trans (hsplit_2K.trans hgap_split)

/-- Dyadic left/right endpoint density multipliers `ρ_L(A; j)` and `ρ_R(A; j)` at scale `2^(-j)`. -/
noncomputable def rhoL (A : Finset ℕ) (hne : A.Nonempty) (j : ℕ) : ℝ :=
  (leftCount A hne (((A.max' hne - A.min' hne : ℕ) : ℝ) / (2 : ℝ) ^ j) : ℝ) /
    ((A.card : ℝ) / (2 : ℝ) ^ j)

noncomputable def rhoR (A : Finset ℕ) (hne : A.Nonempty) (j : ℕ) : ℝ :=
  (rightCount A hne (((A.max' hne - A.min' hne : ℕ) : ℝ) / (2 : ℝ) ^ j) : ℝ) /
    ((A.card : ℝ) / (2 : ℝ) ^ j)

/-- **Theorem 1B (Dyadic Two-Endpoint Density Lower Bound).** -/
theorem dyadic_two_endpoint_bound {A : Finset ℕ} (hne : A.Nonempty)
    {K : ℕ} (hK : 1 ≤ K) (h2K : 2 ^ (K - 1) ≤ A.card) :
    let D : ℝ := ((A.max' hne - A.min' hne : ℕ) : ℝ)
    (D ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2)) *
      ∑ j ∈ Finset.range K,
        (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) ≤ Q A := by
  intro D
  let x : ℕ → ℝ := fun k => if k = 0 then 0 else D / (2 : ℝ) ^ (K - k)
  have hx0 : x 0 = 0 := by simp [x]
  have hx_mono : ∀ k < K, x k ≤ x (k + 1) := by
    intro k hk
    dsimp only [x]
    rw [if_neg (Nat.succ_ne_zero k)]
    split_ifs with h1
    · positivity
    · have hD : 0 ≤ D := Nat.cast_nonneg _
      apply div_le_div_of_nonneg_left hD (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left (Nat.le_succ k) K)
  have hxK : x K ≤ D := by
    dsimp only [x]
    have hK0 : K ≠ 0 := by omega
    rw [if_neg hK0, Nat.sub_self, pow_zero, div_one]
  have hshell := two_endpoint_shell_bound hne x hx0 hx_mono hxK
  rw [Q_eq_gapSqSum_div]
  have ht_pos : (0 : ℝ) < ((A + A).card : ℝ) := by exact_mod_cast (hne.add hne).card_pos
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
  rw [le_div_iff₀ ht_pos]
  have hquad_aux : ∀ (N : ℕ) (m : ℝ), 1 ≤ m →
      (((N * (N + 1) / 2 : ℕ) : ℝ) + 1) ≤ (((N : ℝ) / m) ^ 2 + 2) * m ^ 2 := by
    intro N m hm
    have hm_ne : m ≠ 0 := by linarith
    have hdiv : ((N * (N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have h1 : 2 * (N * (N + 1) / 2) ≤ N * (N + 1) := Nat.mul_div_le _ 2
      have h1r : 2 * ((N * (N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hsq : (((N : ℝ) / m) ^ 2 + 2) * m ^ 2 = (N : ℝ) ^ 2 + 2 * m ^ 2 := by field_simp
    rw [hsq]
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 + 1 := by nlinarith
    have h2 : 1 ≤ m ^ 2 := by nlinarith
    linarith
  have hsum_step :
      (D ^ 2 / (4 * (A.card : ℝ) ^ 2)) *
        ∑ j ∈ Finset.range K, (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) ≤
      ∑ k ∈ Finset.range K,
        ((x (k + 1) - x k) ^ 2 / (((leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1) +
         (x (k + 1) - x k) ^ 2 / (((rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    have hreindex :
        ∑ j ∈ Finset.range K,
          (D ^ 2 / (4 * (A.card : ℝ) ^ 2)) *
            (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) =
        ∑ k ∈ Finset.range K,
          (D ^ 2 / (4 * (A.card : ℝ) ^ 2)) *
            (1 / (rhoL A hne (K - 1 - k) ^ 2 + 2) + 1 / (rhoR A hne (K - 1 - k) ^ 2 + 2)) := by
      refine Finset.sum_bij (fun j _ => K - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨K - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj
        have hinv : K - 1 - (K - 1 - j) = j := by omega
        rw [hinv]
    rw [hreindex]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    let j := K - 1 - k
    have hkj : K - (k + 1) = j := by omega
    have hxk1 : x (k + 1) = D / (2 : ℝ) ^ j := by
      dsimp only [x]
      rw [if_neg (Nat.succ_ne_zero k), hkj]
    have hwidth : D / (2 * (2 : ℝ) ^ j) ≤ x (k + 1) - x k := by
      rw [hxk1]
      dsimp only [x]
      split_ifs with hk0
      · have hD : 0 ≤ D := Nat.cast_nonneg _
        have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [sub_zero]
        have : D / (2 * (2 : ℝ) ^ j) = (D / (2 : ℝ) ^ j) / 2 := by ring
        linarith [div_nonneg hD hp.le]
      · have hkm : K - k = j + 1 := by omega
        rw [hkm, pow_succ]
        have hp : (2 : ℝ) ^ j ≠ 0 := by positivity
        have : D / (2 : ℝ) ^ j - D / ((2 : ℝ) ^ j * 2) = D / (2 * (2 : ℝ) ^ j) := by field_simp; ring
        linarith
    have hwidth_sq : D ^ 2 / (4 * ((2 : ℝ) ^ j) ^ 2) ≤ (x (k + 1) - x k) ^ 2 := by
      have hnn : 0 ≤ D / (2 * (2 : ℝ) ^ j) := by positivity
      have hsq : (D / (2 * (2 : ℝ) ^ j)) ^ 2 ≤ (x (k + 1) - x k) ^ 2 :=
        pow_le_pow_left₀ hnn hwidth 2
      have heq : (D / (2 * (2 : ℝ) ^ j)) ^ 2 = D ^ 2 / (4 * ((2 : ℝ) ^ j) ^ 2) := by ring
      linarith
    have hm_ge1 : 1 ≤ (A.card : ℝ) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j), one_mul]
      have hpow : (2 : ℕ) ^ j ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : (2 : ℕ) ^ j ≤ A.card := hpow.trans h2K
      exact_mod_cast hle
    have hterm_le : ∀ (N : ℕ) (rho : ℝ), rho = (N : ℝ) / ((A.card : ℝ) / (2 : ℝ) ^ j) →
        (D ^ 2 / (4 * (A.card : ℝ) ^ 2)) * (1 / (rho ^ 2 + 2)) ≤
        (x (k + 1) - x k) ^ 2 / (((N * (N + 1) / 2 : ℕ) : ℝ) + 1) := by
      intro N rho hrho
      rw [hrho]
      have hq := hquad_aux N ((A.card : ℝ) / (2 : ℝ) ^ j) hm_ge1
      have hden_pos : 0 < (((N * (N + 1) / 2 : ℕ) : ℝ) + 1) := by positivity
      have hrhs_eq :
          (D ^ 2 / (4 * (A.card : ℝ) ^ 2)) * (1 / (((N : ℝ) / ((A.card : ℝ) / (2 : ℝ) ^ j)) ^ 2 + 2)) =
          (D ^ 2 / (4 * ((2 : ℝ) ^ j) ^ 2)) /
            ((((N : ℝ) / ((A.card : ℝ) / (2 : ℝ) ^ j)) ^ 2 + 2) * ((A.card : ℝ) / (2 : ℝ) ^ j) ^ 2) := by
        have h2p : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hn0 : (A.card : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp
      rw [hrhs_eq]
      calc (D ^ 2 / (4 * ((2 : ℝ) ^ j) ^ 2)) /
              ((((N : ℝ) / ((A.card : ℝ) / (2 : ℝ) ^ j)) ^ 2 + 2) * ((A.card : ℝ) / (2 : ℝ) ^ j) ^ 2)
          ≤ (D ^ 2 / (4 * ((2 : ℝ) ^ j) ^ 2)) / (((N * (N + 1) / 2 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hq
        _ ≤ (x (k + 1) - x k) ^ 2 / (((N * (N + 1) / 2 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right hwidth_sq hden_pos.le
    rw [mul_add]
    apply add_le_add
    · exact hterm_le (leftCount A hne (x (k + 1))) (rhoL A hne j) (by rw [hxk1]; rfl)
    · exact hterm_le (rightCount A hne (x (k + 1))) (rhoR A hne j) (by rw [hxk1]; rfl)
  have hcomb := hsum_step.trans hshell
  have hlhs_eq :
      D ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2) *
        (∑ j ∈ Finset.range K, (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2))) *
        ((A + A).card : ℝ) =
      D ^ 2 / (4 * (A.card : ℝ) ^ 2) *
        ∑ j ∈ Finset.range K, (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) := by
    have ht0 : ((A + A).card : ℝ) ≠ 0 := ne_of_gt ht_pos
    field_simp
  linarith

/-- **Corollary 1B-i (Explicit `Ω(log n / M^2)` lower bound for bounded endpoint density at ANY diameter).** -/
theorem bounded_endpoint_density_log_lower {A : Finset ℕ} (hne : A.Nonempty)
    {K : ℕ} (hK : 1 ≤ K) (h2K : 2 ^ (K - 1) ≤ A.card) {M : ℝ} (_hM : 0 ≤ M)
    (hbnd : (∀ j < K, rhoL A hne j ≤ M) ∨ (∀ j < K, rhoR A hne j ≤ M)) :
    let D : ℝ := ((A.max' hne - A.min' hne : ℕ) : ℝ)
    (D ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2)) * ((K : ℝ) / (M ^ 2 + 2)) ≤ Q A := by
  intro D
  have hmain := dyadic_two_endpoint_bound hne hK h2K
  have hsum : (K : ℝ) / (M ^ 2 + 2) ≤
      ∑ j ∈ Finset.range K, (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) := by
    have hK_eq : (K : ℝ) / (M ^ 2 + 2) = ∑ _j ∈ Finset.range K, (1 / (M ^ 2 + 2)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hK_eq]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hbnd with hL | hR
    · have h1 : 1 / (M ^ 2 + 2) ≤ 1 / (rhoL A hne j ^ 2 + 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hnn : 0 ≤ rhoL A hne j := by unfold rhoL; positivity
        have := pow_le_pow_left₀ hnn (hL j hj) 2
        linarith
      have h2 : 0 ≤ 1 / (rhoR A hne j ^ 2 + 2) := by positivity
      linarith
    · have h1 : 1 / (M ^ 2 + 2) ≤ 1 / (rhoR A hne j ^ 2 + 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hnn : 0 ≤ rhoR A hne j := by unfold rhoR; positivity
        have := pow_le_pow_left₀ hnn (hR j hj) 2
        linarith
      have h2 : 0 ≤ 1 / (rhoL A hne j ^ 2 + 2) := by positivity
      linarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hmain

/-- **Corollary 1B-ii (Explicit `Ω(log log n)` divergence beyond `L^∞`).** -/
theorem sqrt_log_endpoint_density_lower {A : Finset ℕ} (hne : A.Nonempty)
    {K : ℕ} (hK : 1 ≤ K) (h2K : 2 ^ (K - 1) ≤ A.card) {M : ℝ} (_hM : 0 ≤ M)
    (hbnd : (∀ j < K, rhoL A hne j ^ 2 ≤ M ^ 2 * ((j : ℝ) + 1)) ∨
            (∀ j < K, rhoR A hne j ^ 2 ≤ M ^ 2 * ((j : ℝ) + 1))) :
    let D : ℝ := ((A.max' hne - A.min' hne : ℕ) : ℝ)
    (D ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2)) *
      (1 / (M ^ 2 + 2)) * ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) ≤ Q A := by
  intro D
  have hmain := dyadic_two_endpoint_bound hne hK h2K
  have hsum : (1 / (M ^ 2 + 2)) * ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range K, (1 / (rhoL A hne j ^ 2 + 2) + 1 / (rhoR A hne j ^ 2 + 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hprod : (1 / (M ^ 2 + 2)) * (1 / ((j : ℝ) + 1)) = 1 / ((M ^ 2 + 2) * ((j : ℝ) + 1)) := by
      rw [one_div_mul_one_div]
    rw [hprod]
    rcases hbnd with hL | hR
    · have h1 : 1 / ((M ^ 2 + 2) * ((j : ℝ) + 1)) ≤ 1 / (rhoL A hne j ^ 2 + 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := hL j hj; nlinarith
      have h2 : 0 ≤ 1 / (rhoR A hne j ^ 2 + 2) := by positivity
      linarith
    · have h1 : 1 / ((M ^ 2 + 2) * ((j : ℝ) + 1)) ≤ 1 / (rhoR A hne j ^ 2 + 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have := hR j hj; nlinarith
      have h2 : 0 ≤ 1 / (rhoL A hne j ^ 2 + 2) := by positivity
      linarith
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hmain

/-- Exact Cauchy–Schwarz diameter lower bound: `4 * D^2 / (t * (t - 1)) ≤ Q A`. -/
theorem cauchy_schwarz_diam_lower {A : Finset ℕ} (hcard : 2 ≤ A.card) (hA : IsSidon (A : Set ℕ)) :
    let hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let D : ℝ := ((A.max' hne - A.min' hne : ℕ) : ℝ)
    let t : ℝ := ((A + A).card : ℝ)
    4 * D ^ 2 / (t * (t - 1)) ≤ Q A := by
  intro hne D t
  let S := A + A
  have hS : S.Nonempty := hne.add hne
  have hS_card_eq := sidon_card_add A hA
  have hS_ge2 : 2 ≤ S.card := by nlinarith
  have ht_pos : (0 : ℝ) < t := by
    have h0 : 0 < S.card := by omega
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast h0
  have ht1_pos : (0 : ℝ) < t - 1 := by
    have : (2 : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast hS_ge2
    change (2 : ℝ) ≤ t at this
    linarith
  have hminS : S.min' hS = 2 * A.min' hne := by
    apply le_antisymm
    · exact S.min'_le _ (Finset.mem_add.mpr ⟨A.min' hne, A.min'_mem hne, A.min' hne, A.min'_mem hne, by omega⟩)
    · rcases Finset.mem_add.mp (S.min'_mem hS) with ⟨a, ha, b, hb, hab⟩
      have := A.min'_le a ha; have := A.min'_le b hb; omega
  have hmaxS : S.max' hS = 2 * A.max' hne := by
    apply le_antisymm
    · rcases Finset.mem_add.mp (S.max'_mem hS) with ⟨a, ha, b, hb, hab⟩
      have := A.le_max' a ha; have := A.le_max' b hb; omega
    · exact S.le_max' _ (Finset.mem_add.mpr ⟨A.max' hne, A.max'_mem hne, A.max' hne, A.max'_mem hne, by omega⟩)
  have hgap_sum :
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then
          ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
        else 0) = 2 * D := by
    have htele :
        ∑ r ∈ Finset.range (S.card - 1),
          (if h : r + 1 < S.card then
            ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
          else 0) =
        ∑ r ∈ Finset.range (S.card - 1),
          ((if h : r + 1 < S.card then (sortedVal S ⟨r + 1, h⟩ : ℝ) else 0) -
           (if h : r < S.card then (sortedVal S ⟨r, h⟩ : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hlt : r + 1 < S.card := by omega
      have hlt0 : r < S.card := Nat.lt_of_succ_lt hlt
      rw [dif_pos hlt, dif_pos hlt, dif_pos hlt0]
      have hmono : sortedVal S ⟨r, hlt0⟩ ≤ sortedVal S ⟨r + 1, hlt⟩ :=
        (sortedVal_strictMono S).monotone (show (⟨r, hlt0⟩ : Fin S.card) ≤ ⟨r + 1, hlt⟩ by change r ≤ r + 1; omega)
      exact Nat.cast_sub hmono
    rw [htele, Finset.sum_range_sub (fun k => if h : k < S.card then (sortedVal S ⟨k, h⟩ : ℝ) else 0)]
    have hlast : S.card - 1 < S.card := by omega
    rw [dif_pos hlast, dif_pos hS.card_pos, sortedVal_last_eq_max' hS, sortedVal_zero_eq_min' hS,
        hmaxS, hminS]
    have hle : A.min' hne ≤ A.max' hne := A.min'_le _ (A.max'_mem hne)
    have hnat : 2 * A.max' hne = 2 * A.min' hne + 2 * (A.max' hne - A.min' hne) := by omega
    have hr : ((2 * A.max' hne : ℕ) : ℝ) = ((2 * A.min' hne : ℕ) : ℝ) + 2 * D := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this ⊢; exact this
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (S.card - 1))
    (f := fun r => if h : r + 1 < S.card then
      ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ) else 0)
  rw [hgap_sum, Finset.card_range] at hcs
  have hsq_eq :
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then
          ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ) else 0) ^ 2 =
      gapSqSum S := by
    unfold gapSqSum
    apply Finset.sum_congr rfl
    intro r _; split_ifs <;> simp
  rw [hsq_eq] at hcs
  have hcard_sub : ((S.card - 1 : ℕ) : ℝ) = t - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.card)]; push_cast; rfl
  rw [hcard_sub] at hcs
  rw [Q_eq_gapSqSum_div, div_le_div_iff₀ (mul_pos ht_pos ht1_pos) ht_pos]
  nlinarith

/-- Whenever `D ≥ 2 * n^2` and `n ≥ 2`, Cauchy–Schwarz already yields `Q A ≥ 25`. -/
lemma Q_ge_25_of_large_diam {A : Finset ℕ} (hcard : 2 ≤ A.card) (hA : IsSidon (A : Set ℕ))
    (hlarge : 2 * A.card ^ 2 ≤ A.max' (Finset.card_pos.mp (by omega)) - A.min' (Finset.card_pos.mp (by omega))) :
    (25 : ℝ) ≤ Q A := by
  have hcs := cauchy_schwarz_diam_lower hcard hA
  set hne := Finset.card_pos.mp (by omega : 0 < A.card)
  set D : ℝ := ((A.max' hne - A.min' hne : ℕ) : ℝ)
  set t : ℝ := ((A + A).card : ℝ)
  have ht_eq : 2 * t = (A.card : ℝ) * ((A.card : ℝ) + 1) := by
    have hnat := sidon_card_add A hA
    have hr := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hr; exact hr
  have hn_ge2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hD_ge : 2 * (A.card : ℝ) ^ 2 ≤ D := by
    have hr : ((2 * A.card ^ 2 : ℕ) : ℝ) ≤ ((A.max' hne - A.min' hne : ℕ) : ℝ) := by exact_mod_cast hlarge
    push_cast at hr; exact hr
  have ht_pos : 0 < t := by nlinarith
  have ht1_pos : 0 < t - 1 := by nlinarith
  have h25 : (25 : ℝ) ≤ 4 * D ^ 2 / (t * (t - 1)) := by
    rw [le_div_iff₀ (mul_pos ht_pos ht1_pos)]
    have hD2 : 4 * (A.card : ℝ) ^ 4 ≤ D ^ 2 := by nlinarith
    have htt : t * (t - 1) ≤ ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 := by nlinarith
    have hkey : 25 * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 ≤ 16 * (A.card : ℝ) ^ 4 := by
      have : 16 * (A.card : ℝ) ^ 4 - 25 * ((A.card : ℝ) * ((A.card : ℝ) + 1) / 2) ^ 2 =
          (A.card : ℝ) ^ 2 * ((39 * (A.card : ℝ) ^ 2 - 50 * (A.card : ℝ) - 25) / 4) := by ring
      nlinarith
    nlinarith
  exact h25.trans hcs

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
/-! ## Section 3: Finite-n Sliding-Window `L^2` Sidon Inequality -/

/-- Exact finite-`n` sliding-window `L^2` bound for any Sidon set `A0 ⊆ [0, D]` and window `L ≥ 1`:
`∑ j ∈ range (D + L), |{a ∈ A0 | a ≤ j < a + L}|^2 ≤ L^2 + |A0| * L`. -/
lemma sliding_window_l2 {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) {D L : ℕ}
    (hD : ∀ a ∈ A0, a ≤ D) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.range (D + L), ((A0.filter (fun a => a ≤ j ∧ j < a + L)).card) ^ 2 ≤
      L * L + A0.card * L := by
  -- Expand square into double sum over (a, b) ∈ A0 × A0
  have hexpand :
      ∑ j ∈ Finset.range (D + L), ((A0.filter (fun a => a ≤ j ∧ j < a + L)).card) ^ 2 =
      ∑ p ∈ A0 ×ˢ A0, ((Finset.range (D + L)).filter
        (fun j => p.1 ≤ j ∧ j < p.1 + L ∧ p.2 ≤ j ∧ j < p.2 + L)).card := by
    have hstep1 :
        ∑ j ∈ Finset.range (D + L), ((A0.filter (fun a => a ≤ j ∧ j < a + L)).card) ^ 2 =
        ∑ j ∈ Finset.range (D + L), ∑ p ∈ A0 ×ˢ A0,
          if (p.1 ≤ j ∧ j < p.1 + L ∧ p.2 ≤ j ∧ j < p.2 + L) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sq, Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> simp_all
      · symm
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro hc; exact ha ⟨hc.1, hc.2.1⟩
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hexpand]
  -- Partition A0 × A0 into diag (a = b), lt (a < b), gt (b < a)
  let U_lt := (A0 ×ˢ A0).filter (fun p => p.1 < p.2)
  let U_gt := (A0 ×ˢ A0).filter (fun p => p.2 < p.1)
  let U_eq := (A0 ×ˢ A0).filter (fun p => p.1 = p.2)
  let ov : ℕ × ℕ → ℕ := fun p =>
    ((Finset.range (D + L)).filter (fun j => p.1 ≤ j ∧ j < p.1 + L ∧ p.2 ≤ j ∧ j < p.2 + L)).card
  have hdisj1 : Disjoint U_lt U_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [U_lt, U_gt, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (U_lt ∪ U_gt) U_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [U_lt, U_gt, U_eq, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : (U_lt ∪ U_gt) ∪ U_eq = A0 ×ˢ A0 := by
    ext ⟨a, b⟩
    simp only [U_lt, U_gt, U_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  change ∑ p ∈ A0 ×ˢ A0, ov p ≤ L * L + A0.card * L
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Bound diagonal sum: ov (a, a) ≤ L
  have hdiag : ∑ p ∈ U_eq, ov p ≤ A0.card * L := by
    have hcard_eq : U_eq.card = A0.card := by
      have : U_eq = A0.image (fun a => (a, a)) := by ext ⟨a, b⟩; simp [U_eq]; aesop
      rw [this, Finset.card_image_of_injective]; intro a b h; exact (Prod.mk.inj h).1
    calc ∑ p ∈ U_eq, ov p ≤ ∑ _p ∈ U_eq, L := by
          apply Finset.sum_le_sum
          intro p hp
          dsimp only [ov]
          have hsub : (Finset.range (D + L)).filter (fun j => p.1 ≤ j ∧ j < p.1 + L ∧ p.2 ≤ j ∧ j < p.2 + L) ⊆
              Finset.Ico p.1 (p.1 + L) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
            exact ⟨hj.2.1, hj.2.2.1⟩
          exact (Finset.card_le_card hsub).trans (by simp)
      _ = U_eq.card * L := by rw [Finset.sum_const, smul_eq_mul]
      _ = A0.card * L := by rw [hcard_eq]
  -- Symmetry between U_lt and U_gt
  have hsym : ∑ p ∈ U_gt, ov p = ∑ p ∈ U_lt, ov p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [U_gt, U_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp; simp only [U_gt, U_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro p _
      dsimp only [ov]
      congr 1; ext j; simp only [Finset.mem_filter]; tauto
  -- Bound U_lt sum: map (a, b) ↦ b - a injectively into ℕ_{>0}; overlap ≤ L - d
  have hlt_bound : 2 * ∑ p ∈ U_lt, ov p ≤ L * L := by
    have hle_diff : ∑ p ∈ U_lt, ov p ≤ ∑ p ∈ U_lt, (L - (p.2 - p.1)) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [U_lt, Finset.mem_filter] at hp
      dsimp only [ov]
      have hsub : (Finset.range (D + L)).filter (fun j => p.1 ≤ j ∧ j < p.1 + L ∧ p.2 ≤ j ∧ j < p.2 + L) ⊆
          Finset.Ico p.2 (p.1 + L) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
        exact ⟨hj.2.2.2.1, hj.2.2.1⟩
      calc ((Finset.range (D + L)).filter _).card ≤ (Finset.Ico p.2 (p.1 + L)).card := Finset.card_le_card hsub
        _ = p.1 + L - p.2 := by rw [Nat.card_Ico]
        _ = L - (p.2 - p.1) := by omega
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (U_lt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      simp only [U_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      dsimp only at heq
      have hsum : p.2 + q.1 = q.2 + p.1 := by omega
      rcases hA p.2 hp.1.2 q.2 hq.1.2 q.1 hq.1.1 p.1 hp.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h2.symm h1
      · omega
    have himg_sum : ∑ p ∈ U_lt, (L - (p.2 - p.1)) =
        ∑ d ∈ U_lt.image (fun p => p.2 - p.1), (L - d) :=
      (Finset.sum_image (fun p hp q hq h => hinj hp hq h)).symm
    have hrestrict :
        ∑ d ∈ U_lt.image (fun p => p.2 - p.1), (L - d) ≤ ∑ d ∈ Finset.Ico 1 L, (L - d) := by
      have hfilt :
          ∑ d ∈ U_lt.image (fun p => p.2 - p.1), (L - d) =
          ∑ d ∈ (U_lt.image (fun p => p.2 - p.1)).filter (fun d => d < L), (L - d) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d hd hnot
        have hge : L ≤ d := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
        omega
      rw [hfilt]
      apply Finset.sum_le_sum_of_subset
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_image, U_lt, Finset.mem_Ico] at hd ⊢
      rcases hd.1 with ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨by omega, hd.2⟩
    have htri : 2 * ∑ d ∈ Finset.Ico 1 L, (L - d) ≤ L * L := by
      have hgen : ∀ m : ℕ, 2 * ∑ d ∈ Finset.Ico 1 m, (m - d) ≤ m * m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          cases k with
          | zero => simp
          | succ r =>
            have hico : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico, Finset.sum_insert (by simp)]
            have hshift : ∑ d ∈ Finset.Ico 1 (r + 1), (r + 2 - d) =
                (∑ d ∈ Finset.Ico 1 (r + 1), (r + 1 - d)) + (Finset.Ico 1 (r + 1)).card := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro d hd; rw [Finset.mem_Ico] at hd; omega
            rw [hshift, Nat.card_Ico]
            have hsq : (r + 1 + 1) * (r + 1 + 1) = (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by ring
            have hsq2 : (r + 2) * (r + 2) = (r + 1) * (r + 1) + 2 * (r + 1) + 1 := by ring
            omega
      exact hgen L
    omega
  omega

/-- Number of elements of a Sidon set `A0` inside any interval `[u, u + L)` satisfies `k*(k-1) ≤ 2*L`. -/
lemma sidon_interval_card_le {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) (u L : ℕ) :
    let B := A0.filter (fun a => u ≤ a ∧ a < u + L)
    B.card * (B.card - 1) ≤ 2 * L := by
  intro B
  let B' := B.image (fun a => a - u)
  have hinj : Set.InjOn (fun a => a - u) (B : Set ℕ) := by
    intro a ha b hb hab
    simp only [B, Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab; omega
  have hcard : B'.card = B.card := Finset.card_image_of_injOn hinj
  have hSid : IsSidon (B' : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    simp only [B', B, Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at hi₁ hj₁ hi₂ hj₂
    rcases hi₁ with ⟨a₁, ⟨ha₁, hu₁, _⟩, rfl⟩
    rcases hj₁ with ⟨b₁, ⟨hb₁, hv₁, _⟩, rfl⟩
    rcases hi₂ with ⟨a₂, ⟨ha₂, hu₂, _⟩, rfl⟩
    rcases hj₂ with ⟨b₂, ⟨hb₂, hv₂, _⟩, rfl⟩
    rcases hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hle : ∀ x ∈ B', x ≤ L := by
    intro x hx
    simp only [B', B, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with ⟨a, ⟨_, _, haL⟩, rfl⟩
    omega
  rw [← hcard]
  exact sidon_diam_lower hSid hle

/-- Bin index `bin32 D a = min 31 (32 * a / D)` in `Fin 32`. -/
def bin32 (D a : ℕ) : Fin 32 := ⟨min 31 (32 * a / D), by omega⟩

/-- Exact integer cutpoint `cut32 D i`: satisfies `cut32 D i ≤ a ↔ i * D ≤ 32 * a` for `i < 32`. -/
def cut32 (D i : ℕ) : ℕ := if i < 32 then (i * D + 31) / 32 else D + 1

lemma cut32_le_iff {D i a : ℕ} (hi : i < 32) :
    cut32 D i ≤ a ↔ i * D ≤ 32 * a := by
  simp only [cut32, if_pos hi]
  omega

lemma bin32_eq_iff {D a : ℕ} (hD : 0 < D) (ha : a ≤ D) (i : Fin 32) :
    bin32 D a = i ↔ cut32 D i.1 ≤ a ∧ a < cut32 D (i.1 + 1) := by
  constructor
  · intro h
    have hv : min 31 (32 * a / D) = i.1 := congrArg Fin.val h
    by_cases hi : i.1 < 31
    · have hdiv : 32 * a / D = i.1 := by omega
      have h1 : i.1 * D ≤ 32 * a := by
        have := Nat.div_mul_le_self (32 * a) D; rw [hdiv] at this; exact this
      have h2 : 32 * a < (i.1 + 1) * D := by
        have := Nat.lt_div_mul_add hD (a := 32 * a); rw [hdiv] at this
        have : (i.1 + 1) * D = i.1 * D + D := by ring
        omega
      rw [cut32_le_iff i.2]
      refine ⟨h1, ?_⟩
      by_contra hge; push Not at hge
      rw [cut32_le_iff (by omega : i.1 + 1 < 32)] at hge; omega
    · have hi31 : i.1 = 31 := by omega
      have hge31 : 31 ≤ 32 * a / D := by omega
      have h1 : 31 * D ≤ 32 * a := by
        have := Nat.div_mul_le_self (32 * a) D
        have : 31 * D ≤ (32 * a / D) * D := Nat.mul_le_mul_right D hge31
        omega
      rw [hi31, cut32_le_iff (by omega : 31 < 32)]
      exact ⟨h1, by simp [cut32]; omega⟩
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    change min 31 (32 * a / D) = i.1
    rw [cut32_le_iff i.2] at h1
    by_cases hi : i.1 < 31
    · have h2' : ¬ cut32 D (i.1 + 1) ≤ a := by omega
      rw [cut32_le_iff (by omega : i.1 + 1 < 32)] at h2'
      have hge : i.1 ≤ 32 * a / D := (Nat.le_div_iff_mul_le hD).mpr h1
      have hlt : 32 * a / D < i.1 + 1 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
      omega
    · have hi31 : i.1 = 31 := by omega
      have hge : 31 ≤ 32 * a / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [← hi31]; exact h1)
      omega

/-- Bin mass fraction `c32 A0 D i = |{a ∈ A0 | bin32 D a = i}| / |A0|`. -/
noncomputable def c32 (A0 : Finset ℕ) (D : ℕ) (i : Fin 32) : ℝ :=
  ((A0.filter (fun a => bin32 D a = i)).card : ℝ) / (A0.card : ℝ)

lemma sum_c32_eq_one {A0 : Finset ℕ} (hne : A0.Nonempty) (D : ℕ) :
    ∑ i : Fin 32, c32 A0 D i = 1 := by
  unfold c32
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hpart : ∑ i : Fin 32, (A0.filter (fun a => bin32 D a = i)).card = A0.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hij (ha1.2.symm.trans ha2.2)
  have hpart_r : ∑ i : Fin 32, ((A0.filter (fun a => bin32 D a = i)).card : ℝ) = (A0.card : ℝ) := by
    exact_mod_cast hpart
  rw [hpart_r]
  have hne0 : (A0.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  exact mul_inv_cancel₀ hne0

/-- Finite-`n` discrete `L^2` bound across the 32 bins (zero measure theory):
for `n ≥ 10000`, `D < 2 * n^2`, `A0 ⊆ [0, D]` Sidon of size `n`,
`32 * ∑ i : Fin 32, (c32 A0 D i)^2 ≤ (D : ℝ) / n^2 + 600 / Real.sqrt (Real.sqrt n)`. -/
lemma bin_l2_bound_32 {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) {D : ℕ}
    (hD : ∀ a ∈ A0, a ≤ D) (hn : 10000 ≤ A0.card) (hD_lt : D < 2 * A0.card ^ 2) :
    32 * ∑ i : Fin 32, (c32 A0 D i) ^ 2 ≤
      (D : ℝ) / (A0.card : ℝ) ^ 2 + 600 / Real.sqrt (Real.sqrt (A0.card : ℝ)) := by
  let n := A0.card
  let s := Nat.sqrt n
  let L := n * s
  have hD_ge : n * (n - 1) ≤ 2 * D := sidon_diam_lower hA hD
  have hD_pos : 0 < D := by
    have h1 : 10000 * 9999 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hs_ge : 100 ≤ s := by
    rw [Nat.le_sqrt]; omega
  have hs_sq_le : s * s ≤ n := Nat.sqrt_le n
  have hn_lt_s1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hL_pos : 1 ≤ L := Nat.mul_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsw := sliding_window_l2 hA hD hL_pos
  -- Disjoint index sets J i = Ico (cut32 D i) (cut32 D (i+1)) ⊆ range (D + L)
  let w : ℕ → ℕ := fun j => (A0.filter (fun a => a ≤ j ∧ j < a + L)).card
  let J : Fin 32 → Finset ℕ := fun i => Finset.Ico (cut32 D i.1) (cut32 D (i.1 + 1))
  have hcut_mono : ∀ i ≤ 32, cut32 D i ≤ D + 1 := by
    intro i hi
    unfold cut32; split_ifs with h
    · have : i * D ≤ 32 * D := Nat.mul_le_mul_right D (by omega)
      omega
    · omega
  have hcut_step : ∀ i < 32, cut32 D i ≤ cut32 D (i + 1) := by
    intro i hi
    unfold cut32; split_ifs with h1 h2
    · have : (i + 1) * D = i * D + D := by ring
      omega
    · have : i * D ≤ 32 * D := Nat.mul_le_mul_right D (by omega)
      omega
  have hJ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 32)) J := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [J, Finset.mem_Ico] at hx1 hx2
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    have hmono_cut : ∀ a b, a ≤ b → b ≤ 32 → cut32 D a ≤ cut32 D b := by
      intro a b hab hb
      have : ∀ d a, a + d = b → cut32 D a ≤ cut32 D b := by
        intro d
        induction d with
        | zero => intro a hd; simp at hd; rw [hd]
        | succ d ih =>
          intro a hd
          have h1 := hcut_step a (by omega)
          have h2 := ih (a + 1) (by omega)
          omega
      exact this (b - a) a (by omega)
    rcases hlt_or with hlt | hgt
    · have := hmono_cut (i.1 + 1) j.1 (by omega) (by omega); omega
    · have := hmono_cut (j.1 + 1) i.1 (by omega) (by omega); omega
  have hJ_sub : (Finset.univ.biUnion J) ⊆ Finset.range (D + L) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨i, _, hi⟩
    simp only [J, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    have := hcut_mono (i.1 + 1) (by omega)
    omega
  -- Sum of w_j^2 over disjoint J i is ≤ L^2 + n*L
  have hsum_J_sq :
      ∑ i : Fin 32, ∑ j ∈ J i, ((w j : ℝ) ^ 2) ≤ (L : ℝ) ^ 2 + (n : ℝ) * (L : ℝ) := by
    have hnat : ∑ i : Fin 32, ∑ j ∈ J i, (w j) ^ 2 ≤ L * L + n * L := calc
      ∑ i : Fin 32, ∑ j ∈ J i, (w j) ^ 2 = ∑ j ∈ Finset.univ.biUnion J, (w j) ^ 2 :=
        (Finset.sum_biUnion hJ_disj).symm
      _ ≤ ∑ j ∈ Finset.range (D + L), (w j) ^ 2 := Finset.sum_le_sum_of_subset hJ_sub
      _ ≤ L * L + n * L := hsw
    have hle_r : ((∑ i : Fin 32, ∑ j ∈ J i, (w j) ^ 2 : ℕ) : ℝ) ≤ ((L * L + n * L : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hle_r
    simpa [sq] using hle_r
  -- Per-bin border bound: define inner elements A_in i = {a ∈ A0 | bin32 D a = i ∧ a + L ≤ cut32 D (i+1)}
  -- Wait: every a ∈ A_in i appears in all L windows j ∈ [a, a + L) ⊆ J i!
  let binSet : Fin 32 → Finset ℕ := fun i => A0.filter (fun a => bin32 D a = i)
  let borderSet : Fin 32 → Finset ℕ := fun i =>
    A0.filter (fun a => cut32 D (i.1 + 1) - L ≤ a ∧ a < cut32 D (i.1 + 1))
  let innerSet : Fin 32 → Finset ℕ := fun i =>
    (binSet i).filter (fun a => a + L ≤ cut32 D (i.1 + 1))
  have hinner_card : ∀ i : Fin 32, (binSet i).card ≤ (innerSet i).card + (borderSet i).card := by
    intro i
    have hsub : binSet i ⊆ innerSet i ∪ borderSet i := by
      intro a ha
      rw [Finset.mem_union]
      by_cases hle : a + L ≤ cut32 D (i.1 + 1)
      · exact Or.inl (Finset.mem_filter.mpr ⟨ha, hle⟩)
      · right
        have haA : a ∈ A0 := (Finset.mem_filter.mp ha).1
        have hbin : bin32 D a = i := (Finset.mem_filter.mp ha).2
        have hcut := (bin32_eq_iff hD_pos (hD a haA) i).mp hbin
        exact Finset.mem_filter.mpr ⟨haA, by omega, hcut.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hborder_bound : ∀ i : Fin 32, ((borderSet i).card : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
    intro i
    have hk := sidon_interval_card_le hA (cut32 D (i.1 + 1) - L) L
    have hsub : borderSet i ⊆ A0.filter (fun a => cut32 D (i.1 + 1) - L ≤ a ∧ a < (cut32 D (i.1 + 1) - L) + L) := by
      intro a ha
      simp only [borderSet, Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, by omega⟩
    have hc : (borderSet i).card ≤ (A0.filter (fun a => cut32 D (i.1 + 1) - L ≤ a ∧ a < (cut32 D (i.1 + 1) - L) + L)).card :=
      Finset.card_le_card hsub
    have hprod : (borderSet i).card * ((borderSet i).card - 1) ≤ 2 * L := by
      calc (borderSet i).card * ((borderSet i).card - 1)
          ≤ _ * (_ - 1) := Nat.mul_le_mul hc (Nat.sub_le_sub_right hc 1)
        _ ≤ 2 * L := hk
    set k := (borderSet i).card
    have hL_ge : (1000000 : ℝ) ≤ (L : ℝ) := by
      have h1 : 1000000 ≤ n * s := by
        calc 1000000 = 10000 * 100 := by norm_num
          _ ≤ n * s := Nat.mul_le_mul hn hs_ge
      exact_mod_cast h1
    have hsqL : (1000 : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hL_pos_r.le]; linarith
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · have hk_ge1 : 1 ≤ k := by omega
      have hprod_r : (k : ℝ) * ((k : ℝ) - 1) ≤ 2 * (L : ℝ) := by
        have h1 : ((k * (k - 1) : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast hprod
        rw [Nat.cast_mul, Nat.cast_sub hk_ge1] at h1
        push_cast at h1; exact h1
      have hsq_eq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt hL_pos_r.le
      nlinarith
  -- Sum of w_j over J i ≥ L * (innerSet i).card
  have hsum_w_ge : ∀ i : Fin 32, L * (innerSet i).card ≤ ∑ j ∈ J i, w j := by
    intro i
    have hexp : ∑ j ∈ J i, w j =
        ∑ a ∈ A0, ((J i).filter (fun j => a ≤ j ∧ j < a + L)).card := by
      have h1 : ∑ j ∈ J i, w j = ∑ j ∈ J i, ∑ a ∈ A0, if a ≤ j ∧ j < a + L then 1 else 0 := by
        apply Finset.sum_congr rfl; intro j _; dsimp [w]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hexp]
    calc L * (innerSet i).card = ∑ _a ∈ innerSet i, L := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ innerSet i, ((J i).filter (fun j => a ≤ j ∧ j < a + L)).card := by
          apply Finset.sum_le_sum
          intro a ha
          have ha_bin := (Finset.mem_filter.mp ha).1
          have haA := (Finset.mem_filter.mp ha_bin).1
          have hbin := (Finset.mem_filter.mp ha_bin).2
          have hle_cut := (Finset.mem_filter.mp ha).2
          have hcut := (bin32_eq_iff hD_pos (hD a haA) i).mp hbin
          have hsub : Finset.Ico a (a + L) ⊆ (J i).filter (fun j => a ≤ j ∧ j < a + L) := by
            intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
            exact ⟨⟨by omega, by omega⟩, hj.1, hj.2⟩
          calc L = (Finset.Ico a (a + L)).card := by rw [Nat.card_Ico]; omega
            _ ≤ ((J i).filter (fun j => a ≤ j ∧ j < a + L)).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A0, ((J i).filter (fun j => a ≤ j ∧ j < a + L)).card := by
          apply Finset.sum_le_sum_of_subset
          intro a ha; exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  -- Cauchy–Schwarz on each J i: (L * (innerSet i).card)^2 ≤ (J i).card * ∑ j ∈ J i, (w j)^2
  have hJ_card_le : ∀ i : Fin 32, ((J i).card : ℝ) ≤ (D : ℝ) / 32 + 2 := by
    intro i
    have hnat : (J i).card ≤ D / 32 + 2 := by
      dsimp only [J]; rw [Nat.card_Ico]
      unfold cut32
      have hi := i.2
      have hmul : (i.1 + 1) * D = i.1 * D + D := by ring
      have h31 : i.1 = 31 → i.1 * D = 31 * D := fun h => by rw [h]
      split_ifs <;> omega
    have h1 : ((J i).card : ℝ) ≤ ((D / 32 + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((D / 32 : ℕ) : ℝ) ≤ (D : ℝ) / 32 := by
      have : (D / 32) * 32 ≤ D := Nat.div_mul_le_self D 32
      have hr : ((D / 32 : ℕ) : ℝ) * 32 ≤ (D : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1; linarith
  have hinner_sq_sum :
      (L : ℝ) ^ 2 * ∑ i : Fin 32, ((innerSet i).card : ℝ) ^ 2 ≤
      ((D : ℝ) / 32 + 2) * ((L : ℝ) ^ 2 + (n : ℝ) * (L : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin 32, (L : ℝ) ^ 2 * ((innerSet i).card : ℝ) ^ 2
        ≤ ∑ i : Fin 32, ((D : ℝ) / 32 + 2) * ∑ j ∈ J i, ((w j : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          have hcs := sq_sum_le_card_mul_sum_sq (s := J i) (f := fun j => (w j : ℝ))
          have hge : (L : ℝ) * ((innerSet i).card : ℝ) ≤ ∑ j ∈ J i, (w j : ℝ) := by
            have := hsum_w_ge i; exact_mod_cast this
          have hsq : ((L : ℝ) * ((innerSet i).card : ℝ)) ^ 2 ≤ (∑ j ∈ J i, (w j : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hge 2
          have hJc := hJ_card_le i
          have hsum_nn : 0 ≤ ∑ j ∈ J i, ((w j : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          calc (L : ℝ) ^ 2 * ((innerSet i).card : ℝ) ^ 2 = ((L : ℝ) * ((innerSet i).card : ℝ)) ^ 2 := by ring
            _ ≤ (∑ j ∈ J i, (w j : ℝ)) ^ 2 := hsq
            _ ≤ ((J i).card : ℝ) * ∑ j ∈ J i, ((w j : ℝ) ^ 2) := hcs
            _ ≤ ((D : ℝ) / 32 + 2) * ∑ j ∈ J i, ((w j : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hJc hsum_nn
      _ = ((D : ℝ) / 32 + 2) * ∑ i : Fin 32, ∑ j ∈ J i, ((w j : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((D : ℝ) / 32 + 2) * ((L : ℝ) ^ 2 + (n : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_J_sq (by positivity)
  -- Divide by L^2 * n^2 and bound c_i^2 via (inner_i / n + 2√L / n)^2
  let eps : ℝ := 2 * Real.sqrt (L : ℝ) / (n : ℝ)
  have heps_nn : 0 ≤ eps := by positivity
  have hci_le : ∀ i : Fin 32, c32 A0 D i ≤ ((innerSet i).card : ℝ) / (n : ℝ) + eps := by
    intro i
    unfold c32
    have h1 : ((binSet i).card : ℝ) ≤ ((innerSet i).card : ℝ) + ((borderSet i).card : ℝ) := by
      exact_mod_cast hinner_card i
    have h2 := hborder_bound i
    dsimp only [eps]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsum_ci_sq :
      ∑ i : Fin 32, (c32 A0 D i) ^ 2 ≤
      ∑ i : Fin 32, (((innerSet i).card : ℝ) / (n : ℝ)) ^ 2 + 2 * eps + 32 * eps ^ 2 := by
    have hterm : ∀ i : Fin 32, (c32 A0 D i) ^ 2 ≤
        (((innerSet i).card : ℝ) / (n : ℝ)) ^ 2 + 2 * eps * (((innerSet i).card : ℝ) / (n : ℝ)) + eps ^ 2 := by
      intro i
      have hci_nn : 0 ≤ c32 A0 D i := by unfold c32; positivity
      have hsq := pow_le_pow_left₀ hci_nn (hci_le i) 2
      linarith [hsq]
    have hsum1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul] at hsum1
    have hinner_sum_le : ∑ i : Fin 32, ((innerSet i).card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [← sum_c32_eq_one (Finset.card_pos.mp (show 0 < A0.card by omega)) D]
      apply Finset.sum_le_sum
      intro i _
      unfold c32
      apply div_le_div_of_nonneg_right _ hn_pos.le
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    nlinarith
  have hinner_div :
      32 * ∑ i : Fin 32, (((innerSet i).card : ℝ) / (n : ℝ)) ^ 2 ≤
      ((D : ℝ) / (n : ℝ) ^ 2 + 64 / (n : ℝ) ^ 2) * (1 + (n : ℝ) / (L : ℝ)) := by
    have hdiv_sum :
        ∑ i : Fin 32, (((innerSet i).card : ℝ) / (n : ℝ)) ^ 2 =
        (∑ i : Fin 32, ((innerSet i).card : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv_sum]
    have hL2_pos : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos_r
    have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hmul := hinner_sq_sum
    have hstep :
        ∑ i : Fin 32, ((innerSet i).card : ℝ) ^ 2 ≤
        ((D : ℝ) / 32 + 2) * (1 + (n : ℝ) / (L : ℝ)) := by
      rw [← mul_le_mul_iff_right₀ hL2_pos]
      have hrhs : ((D : ℝ) / 32 + 2) * (1 + (n : ℝ) / (L : ℝ)) * (L : ℝ) ^ 2 =
          ((D : ℝ) / 32 + 2) * ((L : ℝ) ^ 2 + (n : ℝ) * (L : ℝ)) := by
        have : (L : ℝ) ≠ 0 := ne_of_gt hL_pos_r
        field_simp
      linarith
    calc 32 * ((∑ i : Fin 32, ((innerSet i).card : ℝ) ^ 2) / (n : ℝ) ^ 2)
        ≤ 32 * (((D : ℝ) / 32 + 2) * (1 + (n : ℝ) / (L : ℝ)) / (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstep hn2_pos.le) (by norm_num)
      _ = ((D : ℝ) / (n : ℝ) ^ 2 + 64 / (n : ℝ) ^ 2) * (1 + (n : ℝ) / (L : ℝ)) := by ring
  -- Now bound all error terms by 600 / √(√n) using n ≥ 10000 and D < 2 n^2
  set q : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hsqn_ge : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; have : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq_ge : (10 : ℝ) ≤ q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hq_pos : 0 < q := by linarith
  have hq2 : q ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (by positivity)
  have hq4 : q ^ 4 = (n : ℝ) := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Real.sqrt (n : ℝ) ^ 2 := by rw [hq2]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_le_sqn : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
    have h1 : ((s * s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_sq_le
    push_cast at h1; linarith
  have hsqn_le_s1 : Real.sqrt (n : ℝ) ≤ (s : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : n ≤ (s + 1) * (s + 1) := le_of_lt hn_lt_s1
    have hr : (n : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hr; linarith
  have hs_ge_half : Real.sqrt (n : ℝ) / 2 ≤ (s : ℝ) := by
    have : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    linarith
  have hL_eq : (L : ℝ) = (n : ℝ) * (s : ℝ) := by exact_mod_cast rfl
  have hsqrtL_le : Real.sqrt (L : ℝ) ≤ q ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hL_eq]
    have hq6 : (q ^ 3) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc (q ^ 3) ^ 2 = q ^ 4 * q ^ 2 := by ring
        _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hq4, hq2]
    rw [hq6]
    exact mul_le_mul_of_nonneg_left hs_le_sqn hn_pos.le
  have heps_le : eps ≤ 2 / q := by
    dsimp only [eps]
    rw [div_le_div_iff₀ hn_pos hq_pos]
    have h1 : Real.sqrt (L : ℝ) * q ≤ q ^ 3 * q := mul_le_mul_of_nonneg_right hsqrtL_le hq_pos.le
    have h2 : q ^ 3 * q = (n : ℝ) := by rw [← hq4]; ring
    linarith
  have hnL_le : (n : ℝ) / (L : ℝ) ≤ 2 / q ^ 2 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    rw [hL_eq, div_mul_eq_div_div, div_self (ne_of_gt hn_pos)]
    rw [div_le_div_iff₀ hs_pos (by positivity)]
    linarith [hs_ge_half, hq2]
  have hD_le_2 : (D : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have h1 : D ≤ 2 * n ^ 2 := le_of_lt hD_lt
    have hr : (D : ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hr; exact hr
  have h64_n2 : 64 / (n : ℝ) ^ 2 ≤ 1 / q := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hq_pos]
    have hq3 : (1000 : ℝ) ≤ q ^ 3 := by nlinarith [hq_ge]
    have hq7 : 64 * q ≤ q ^ 4 * q ^ 4 := by
      have hq4_ge : (10000 : ℝ) ≤ q ^ 4 := by nlinarith [hq3, hq_ge]
      have hq_le_q4 : q ≤ q ^ 4 := by nlinarith [hq3, hq_ge]
      nlinarith
    rw [hq4] at hq7
    linarith
  have hq2_le : 2 / q ^ 2 ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith [hq_ge]
  have heps2_le : eps ^ 2 ≤ 4 / q ^ 2 := by
    have h1 : eps ^ 2 ≤ (2 / q) ^ 2 := pow_le_pow_left₀ heps_nn heps_le 2
    linarith [show (2 / q) ^ 2 = 4 / q ^ 2 by ring]
  have h1_nn : 0 ≤ 1 / q := by positivity
  have hterm1 : ((D : ℝ) / (n : ℝ) ^ 2 + 64 / (n : ℝ) ^ 2) * (1 + (n : ℝ) / (L : ℝ)) ≤
      (D : ℝ) / (n : ℝ) ^ 2 + 5 / q := by
    have h1 : (D : ℝ) / (n : ℝ) ^ 2 + 64 / (n : ℝ) ^ 2 ≤ (D : ℝ) / (n : ℝ) ^ 2 + 1 / q := by linarith
    have h2 : 1 + (n : ℝ) / (L : ℝ) ≤ 1 + 1 / q := by linarith
    have h3 : ((D : ℝ) / (n : ℝ) ^ 2 + 64 / (n : ℝ) ^ 2) * (1 + (n : ℝ) / (L : ℝ)) ≤
        ((D : ℝ) / (n : ℝ) ^ 2 + 1 / q) * (1 + 1 / q) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hq_inv_le : 1 / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have h4 : (1 / q) * (1 / q) ≤ 1 / q := by nlinarith
    have h5 : ((D : ℝ) / (n : ℝ) ^ 2) * (1 / q) ≤ 2 * (1 / q) :=
      mul_le_mul_of_nonneg_right hD_le_2 h1_nn
    have h6 : ((D : ℝ) / (n : ℝ) ^ 2 + 1 / q) * (1 + 1 / q) =
        (D : ℝ) / (n : ℝ) ^ 2 + ((D : ℝ) / (n : ℝ) ^ 2) * (1 / q) + 1 / q + (1 / q) * (1 / q) := by ring
    have h7 : 5 / q = 5 * (1 / q) := by ring
    rw [h7]; linarith [h3, h4, h5, h6]
  have hcomb : 32 * ∑ i : Fin 32, (c32 A0 D i) ^ 2 ≤
      32 * ∑ i : Fin 32, (((innerSet i).card : ℝ) / (n : ℝ)) ^ 2 + 64 * eps + 1024 * eps ^ 2 := by
    linarith
  have h600 : 5 / q + 64 * eps + 1024 * eps ^ 2 ≤ 600 / q := by
    have hw : 1 / q ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
    have e1 : eps ≤ 2 * (1 / q) := by
      have := heps_le; rwa [show 2 / q = 2 * (1 / q) by ring] at this
    have e2 : eps ^ 2 ≤ (2 * (1 / q)) ^ 2 := pow_le_pow_left₀ heps_nn e1 2
    have e3 : (1 / q) * (1 / q) ≤ (1 / q) * (1 / 10) := mul_le_mul_of_nonneg_left hw h1_nn
    have c5 : 5 / q = 5 * (1 / q) := by ring
    have c600 : 600 / q = 600 * (1 / q) := by ring
    rw [c5, c600]
    nlinarith [e1, e2, e3]
  linarith

/-! ## Section 4: Finite-n 4-Site Correlation Inequality (`P_E(h) ≤ 4 P_S(h)`) -/

/-- Nonzero signed difference set `E(A0) = {a - b : a, b ∈ A0, a ≠ b} ⊂ ℤ`. -/
def diffSet (A0 : Finset ℕ) : Finset ℤ :=
  ((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2)).image (fun p => (p.1 : ℤ) - (p.2 : ℤ))

/-- Lag-`h` sumset pair count `P_S(S, h) = |{s ∈ S | s + h ∈ S}|`. -/
def P_S (S : Finset ℕ) (h : ℕ) : ℕ :=
  (S.filter (fun s => s + h ∈ S)).card

/-- Lag-`h` difference-set pair count `P_E(A0, h) = |{u ∈ E(A0) | u + h ∈ E(A0)}|`. -/
def P_E (A0 : Finset ℕ) (h : ℕ) : ℕ :=
  ((diffSet A0).filter (fun u => u + (h : ℤ) ∈ diffSet A0)).card

/-- Exact 4-site lag correlation inequality: `P_E(A0, h) ≤ 4 * P_S(A0 + A0, h)` for all `h ≥ 1`. -/
lemma four_site_lag_le {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) {h : ℕ} :
    P_E A0 h ≤ 4 * P_S (A0 + A0) h := by
  let Q4 := ((A0 ×ˢ A0) ×ˢ (A0 ×ˢ A0)).filter (fun q => q.2.1 + q.2.2 = q.1.1 + q.1.2 + h)
  -- Step 1: P_E A0 h ≤ Q4.card via picking (b, d) for u and (c, a) for u + h
  have h1 : P_E A0 h ≤ Q4.card := by
    let E_h := (diffSet A0).filter (fun u => u + (h : ℤ) ∈ diffSet A0)
    have hex : ∀ u ∈ E_h, ∃ q ∈ Q4, (q.1.2 : ℤ) - (q.2.2 : ℤ) = u := by
      intro u hu
      simp only [E_h, Finset.mem_filter, diffSet, Finset.mem_image, Finset.mem_product] at hu
      rcases hu.1 with ⟨⟨b, d⟩, ⟨⟨hb, hd⟩, hbd⟩, hEq1⟩
      rcases hu.2 with ⟨⟨c, a⟩, ⟨⟨hc, ha⟩, hca⟩, hEq2⟩
      refine ⟨((a, b), (c, d)), ?_, hEq1⟩
      simp only [Q4, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
      omega
    choose f hf_mem hf_eq using fun u (hu : u ∈ E_h) => hex u hu
    refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ E_h then f u hu else ((0, 0), (0, 0))) ?_ ?_
    · intro u hu
      have hu' : u ∈ E_h := Finset.mem_coe.mp hu
      simp only [dif_pos hu', Finset.mem_coe]
      exact hf_mem u hu'
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ E_h := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ E_h := Finset.mem_coe.mp hu₂
      dsimp only at heq
      rw [dif_pos hu₁', dif_pos hu₂'] at heq
      have e1 := hf_eq u₁ hu₁'
      have e2 := hf_eq u₂ hu₂'
      rw [heq] at e1
      linarith
  -- Step 2: Q4.card ≤ 4 * P_S (A0 + A0) h via projection q ↦ q.1.1 + q.1.2
  have h2 : Q4.card ≤ 4 * P_S (A0 + A0) h := by
    let S_h := (A0 + A0).filter (fun s => s + h ∈ A0 + A0)
    have hmap : ∀ q ∈ Q4, q.1.1 + q.1.2 ∈ S_h := by
      intro q hq
      simp only [Q4, Finset.mem_filter, Finset.mem_product] at hq
      simp only [S_h, Finset.mem_filter, Finset.mem_add]
      exact ⟨⟨q.1.1, hq.1.1.1, q.1.2, hq.1.1.2, rfl⟩,
             ⟨q.2.1, hq.1.2.1, q.2.2, hq.1.2.2, hq.2⟩⟩
    have hfib : ∀ s ∈ S_h, (Q4.filter (fun q => q.1.1 + q.1.2 = s)).card ≤ 4 := by
      intro s _
      -- Any two pairs (x1, x2) ∈ A0^2 with x1 + x2 = s give at most 2 choices; same for s + h
      have hpair_le2 : ∀ m : ℕ, ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = m)).card ≤ 2 := by
        intro m
        by_cases hne : ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = m)).Nonempty
        · obtain ⟨⟨x, y⟩, hxy⟩ := hne
          simp only [Finset.mem_filter, Finset.mem_product] at hxy
          have hsub : (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = m) ⊆ {(x, y), (y, x)} := by
            intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter, Finset.mem_product] at hab
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            exact hA a hab.1.1 x hxy.1.1 b hab.1.2 y hxy.1.2 (hab.2.trans hxy.2.symm)
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hsub : Q4.filter (fun q => q.1.1 + q.1.2 = s) ⊆
          ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)) ×ˢ
          ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s + h)) := by
        intro q hq
        simp only [Q4, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.1.1, hq.2⟩, ⟨hq.1.1.2, by omega⟩⟩
      calc (Q4.filter (fun q => q.1.1 + q.1.2 = s)).card
          ≤ (((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)) ×ˢ
             ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s + h))).card := Finset.card_le_card hsub
        _ = ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)).card *
            ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s + h)).card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul (hpair_le2 s) (hpair_le2 (s + h))
        _ = 4 := rfl
    have hcard_eq : Q4.card = ∑ s ∈ S_h, (Q4.filter (fun q => q.1.1 + q.1.2 = s)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hq => ⟨q.1.1 + q.1.2, hmap q hq, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
      · intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    calc Q4.card = ∑ s ∈ S_h, (Q4.filter (fun q => q.1.1 + q.1.2 = s)).card := hcard_eq
      _ ≤ ∑ _s ∈ S_h, 4 := Finset.sum_le_sum hfib
      _ = S_h.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * P_S (A0 + A0) h := by
          have hPS : P_S (A0 + A0) h = S_h.card := rfl
          rw [hPS]; ring
  exact h1.trans h2

/-- Short-gap penalty `e4 d = (4 - d)(5 - d)` for `1 ≤ d < 4`, zero for `d ≥ 4`. -/
def e4 (d : ℕ) : ℕ := if d < 4 then (4 - d) * (5 - d) else 0

/-- Charging short sumset pairs `P_S(1), P_S(2), P_S(3)` to consecutive gaps via `e4`. -/
lemma gap_e4_ge_four_site {S : Finset ℕ} (hS : S.Nonempty) :
    2 * (3 * P_S S 1 + 2 * P_S S 2 + P_S S 3) ≤
    ∑ r ∈ Finset.range (S.card - 1),
      if h : r + 1 < S.card then
        e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩)
      else 0 := by
  have hPS_le : ∀ h : ℕ, 1 ≤ h →
      P_S S h ≤ ((Finset.range (S.card - 1)).filter (fun r =>
        if hlt : r + 1 < S.card then
          sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ ≤ h
        else False)).card := by
    intro h hh
    let T := (Finset.range (S.card - 1)).filter (fun r =>
      if hlt : r + 1 < S.card then
        sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ ≤ h
      else False)
    refine Finset.card_le_card_of_injOn
      (fun s => if hs : s ∈ S then ((S.orderIsoOfFin rfl).symm ⟨s, hs⟩).1 else 0) ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter] at hs
      dsimp only
      rw [dif_pos hs.1]
      set i := (S.orderIsoOfFin rfl).symm ⟨s, hs.1⟩
      have hi_val : sortedVal S i = s := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s, hs.1⟩)
      set j := (S.orderIsoOfFin rfl).symm ⟨s + h, hs.2⟩
      have hj_val : sortedVal S j = s + h := congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨s + h, hs.2⟩)
      have hij : i < j := (sortedVal_strictMono S).lt_iff_lt.mp (by omega)
      have hi_lt : i.1 + 1 < S.card := by have := j.2; omega
      have hsucc_le : (⟨i.1 + 1, hi_lt⟩ : Fin S.card) ≤ j := by change i.1 + 1 ≤ j.1; omega
      have hval_le : sortedVal S ⟨i.1 + 1, hi_lt⟩ ≤ s + h := by
        rw [← hj_val]; exact (sortedVal_strictMono S).monotone hsucc_le
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, dif_pos hi_lt]
      refine ⟨by omega, ?_⟩
      have hi_eq : (⟨i.1, Nat.lt_of_succ_lt hi_lt⟩ : Fin S.card) = i := Fin.ext rfl
      rw [hi_eq, hi_val]; omega
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
      dsimp only at heq
      rw [dif_pos hs₁.1, dif_pos hs₂.1] at heq
      have hfin : (S.orderIsoOfFin rfl).symm ⟨s₁, hs₁.1⟩ = (S.orderIsoOfFin rfl).symm ⟨s₂, hs₂.1⟩ :=
        Fin.ext heq
      have hsub := (S.orderIsoOfFin rfl).symm.injective hfin
      exact congrArg Subtype.val hsub
  have h1 := hPS_le 1 (by omega)
  have h2 := hPS_le 2 (by omega)
  have h3 := hPS_le 3 (by omega)
  -- Express each filtered card as a sum of 0/1 indicators and sum pointwise!
  let ind : ℕ → ℕ → ℕ := fun h r =>
    if hlt : r + 1 < S.card then
      if sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ ≤ h then 1 else 0
    else 0
  have hind_eq : ∀ h, ((Finset.range (S.card - 1)).filter (fun r =>
      if hlt : r + 1 < S.card then
        sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ ≤ h
      else False)).card = ∑ r ∈ Finset.range (S.card - 1), ind h r := by
    intro h
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [ind]
    split_ifs <;> simp_all
  rw [hind_eq 1] at h1; rw [hind_eq 2] at h2; rw [hind_eq 3] at h3
  calc 2 * (3 * P_S S 1 + 2 * P_S S 2 + P_S S 3)
      ≤ 2 * (3 * ∑ r ∈ Finset.range (S.card - 1), ind 1 r +
             2 * ∑ r ∈ Finset.range (S.card - 1), ind 2 r +
             ∑ r ∈ Finset.range (S.card - 1), ind 3 r) := by omega
    _ = ∑ r ∈ Finset.range (S.card - 1), (6 * ind 1 r + 4 * ind 2 r + 2 * ind 3 r) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ ∑ r ∈ Finset.range (S.card - 1),
          if h : r + 1 < S.card then
            e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩)
          else 0 := by
        apply Finset.sum_le_sum
        intro r _
        dsimp only [ind, e4]
        by_cases hlt : r + 1 < S.card
        · simp only [dif_pos hlt]
          have hpos : 1 ≤ sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ := by
            have hltv := sortedVal_strictMono S (show (⟨r, Nat.lt_of_succ_lt hlt⟩ : Fin S.card) < ⟨r + 1, hlt⟩ by
              change r < r + 1; omega)
            omega
          set d := sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩
          have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
          rcases hd_cases with hd | hd | hd | hd4
          · rw [hd]; norm_num
          · rw [hd]; norm_num
          · rw [hd]; norm_num
          · have h1 : ¬ d ≤ 1 := by omega
            have h2 : ¬ d ≤ 2 := by omega
            have h3 : ¬ d ≤ 3 := by omega
            have h4 : ¬ d < 4 := by omega
            simp [h1, h2, h3, h4]
        · simp [dif_neg hlt]

/-- 4-site window count `Y(A0, u) = |E(A0) ∩ [u, u+3]|`. -/
def winY (A0 : Finset ℕ) (u : ℤ) : ℕ :=
  ((diffSet A0).filter (fun d => u ≤ d ∧ d ≤ u + 3)).card

/-- Exact falling-factorial window identity:
`∑ u ∈ Icc (-D - 3) D, Y(u) * (Y(u) - 1) = 2 * (3 * P_E 1 + 2 * P_E 2 + P_E 3)`. -/
lemma window_Y_falling_fact {A0 : Finset ℕ} {D : ℕ} (hD : ∀ a ∈ A0, a ≤ D) :
    ∑ u ∈ Finset.Icc (-(D : ℤ) - 3) (D : ℤ), winY A0 u * (winY A0 u - 1) =
    2 * (3 * P_E A0 1 + 2 * P_E A0 2 + P_E A0 3) := by
  let E := diffSet A0
  let U := Finset.Icc (-(D : ℤ) - 3) (D : ℤ)
  -- For each u, Y(u)*(Y(u)-1) = |{(d1, d2) ∈ E × E | d1 ≠ d2 ∧ u ≤ d1 ≤ u+3 ∧ u ≤ d2 ≤ u+3}|
  have hY_eq : ∀ u : ℤ,
      winY A0 u * (winY A0 u - 1) =
      ((E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3)).card := by
    intro u
    let Eu := E.filter (fun d => u ≤ d ∧ d ≤ u + 3)
    have h1 : (Eu ×ˢ Eu).filter (fun p => p.1 ≠ p.2) =
        (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3) := by
      ext ⟨x, y⟩; simp only [Eu, Finset.mem_filter, Finset.mem_product]; tauto
    rw [← h1]
    have hoff : (Eu ×ˢ Eu).filter (fun p => p.1 ≠ p.2) = Eu.offDiag := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]; tauto
    rw [hoff, Finset.offDiag_card]
    show Eu.card * (Eu.card - 1) = Eu.card * Eu.card - Eu.card
    rw [Nat.mul_sub_one]
  -- Swap sum over u ∈ U and sum over (d1, d2) ∈ E × E
  have hswap :
      ∑ u ∈ U, winY A0 u * (winY A0 u - 1) =
      ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2),
        (U.filter (fun u => u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3)).card := by
    have hstep1 :
        ∑ u ∈ U, winY A0 u * (winY A0 u - 1) =
        ∑ u ∈ U, ∑ p ∈ (E ×ˢ E).filter (fun p => p.1 ≠ p.2),
          if (u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [hY_eq u, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp_all
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hswap]
  -- Every d ∈ E lies in [-D, D], so for p.1 < p.2 with p.2 - p.1 = h ∈ {1, 2, 3},
  -- the valid u are Icc (p.2 - 3) p.1 ⊆ U, of cardinality 4 - h!
  have hE_bnd : ∀ d ∈ E, -(D : ℤ) ≤ d ∧ d ≤ (D : ℤ) := by
    intro d hd
    simp only [E, diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hd
    rcases hd with ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, _⟩, rfl⟩
    have haD := hD a ha; have hbD := hD b hb; omega
  let P_lt := (E ×ˢ E).filter (fun p => p.1 < p.2)
  let P_gt := (E ×ˢ E).filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2; omega
  have hunion : P_lt ∪ P_gt = (E ×ˢ E).filter (fun p => p.1 ≠ p.2) := by
    ext p; simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  rw [← hunion, Finset.sum_union hdisj]
  have hgt_eq : ∑ p ∈ P_gt, (U.filter (fun u => u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3)).card =
      ∑ p ∈ P_lt, (U.filter (fun u => u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3)).card := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro p _; congr 1; ext u; simp only [Finset.mem_filter]; tauto
  rw [hgt_eq, ← two_mul]
  congr 1
  -- Evaluate fiber size on P_lt: equals (if p.2 = p.1 + 1 then 3 else if p.2 = p.1 + 2 then 2 else if p.2 = p.1 + 3 then 1 else 0)
  have hterm : ∀ p ∈ P_lt,
      (U.filter (fun u => u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3)).card =
      (if p.2 = p.1 + 1 then 3 else 0) + (if p.2 = p.1 + 2 then 2 else 0) + (if p.2 = p.1 + 3 then 1 else 0) := by
    intro p hp
    simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
    have hb1 := hE_bnd p.1 hp.1.1
    have hb2 := hE_bnd p.2 hp.1.2
    have hEq_set : U.filter (fun u => u ≤ p.1 ∧ p.1 ≤ u + 3 ∧ u ≤ p.2 ∧ p.2 ≤ u + 3) =
        Finset.Icc (p.2 - 3) p.1 := by
      ext u; simp only [U, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq_set, Int.card_Icc]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcount : ∀ (k c : ℕ), 1 ≤ k →
      ∑ p ∈ P_lt, (if p.2 = p.1 + (k : ℤ) then c else 0) = c * P_E A0 k := by
    intro k c hk
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1.1, by rw [← hp.2]; exact hp.1.1.2⟩
    · intro p hp q hq heq
      simp only [P_lt, Finset.mem_filter] at hp hq
      exact Prod.ext heq (by omega)
    · intro u hu
      simp only [Finset.mem_filter] at hu
      refine ⟨(u, u + (k : ℤ)), ?_, rfl⟩
      simp only [P_lt, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hu.1, hu.2⟩, by omega⟩, trivial⟩
  have e1 := hcount 1 3 (by omega)
  have e2 := hcount 2 2 (by omega)
  have e3 := hcount 3 1 (by omega)
  push_cast at e1 e2 e3
  rw [e1, e2, e3, one_mul]

/-- Difference band indicator weight `B_int i j ∈ {0, 4, 8, 12}` for radii `(27, 13, 4)`. -/
def B_int (i j : Fin 32) : ℕ :=
  let d := if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1
  (if d ≤ 26 then 4 else 0) + (if d ≤ 12 then 4 else 0) + (if d ≤ 3 then 4 else 0)

/-- Exact 4-site integer band lower bound on `e4` for the 32-bin grid with radii `(27, 13, 4)`. -/
lemma band_e4_lower_32 {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) {D : ℕ}
    (h0 : 0 ∈ A0) (hD_mem : D ∈ A0) (hD : ∀ a ∈ A0, a ≤ D) (hD_pos : 0 < D) :
    let S := A0 + A0
    (1 / 2 : ℝ) *
      (∑ i : Fin 32, ∑ j : Fin 32,
        (B_int i j : ℝ) * ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
          ((A0.filter (fun a => bin32 D a = j)).card : ℝ) -
        12 * (A0.card : ℝ) -
        (130 * (D : ℝ) / 32 + 100)) ≤
      ∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
        else 0 := by
  intro S
  have hne : A0.Nonempty := ⟨0, h0⟩
  have hS : S.Nonempty := hne.add hne
  have hchain_nat :
      ∑ u ∈ Finset.Icc (-(D : ℤ) - 3) (D : ℤ), winY A0 u * (winY A0 u - 1) ≤
      4 * ∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩)
        else 0 := by
    have h1 := window_Y_falling_fact hD
    have h2 := gap_e4_ge_four_site hS
    have hl1 : P_E A0 1 ≤ 4 * P_S S 1 := four_site_lag_le hA
    have hl2 : P_E A0 2 ≤ 4 * P_S S 2 := four_site_lag_le hA
    have hl3 : P_E A0 3 ≤ 4 * P_S S 3 := four_site_lag_le hA
    omega
  -- Falling factorial lower bound: for each l ∈ {1, 2, 3} and radius R_l = k_l * D / 32 + 5 (capped at D):
  -- Y(u)*(Y(u)-1) ≥ 2 * ∑_{l=1}^3 ((Y(u) : ℤ) - l) * 1_{u ∈ [-R_l - 3, R_l]}
  let R1 : ℤ := min (D : ℤ) ((27 * D / 32 + 5 : ℕ) : ℤ)
  let R2 : ℤ := min (D : ℤ) ((13 * D / 32 + 5 : ℕ) : ℤ)
  let R3 : ℤ := min (D : ℤ) ((4 * D / 32 + 5 : ℕ) : ℤ)
  let U := Finset.Icc (-(D : ℤ) - 3) (D : ℤ)
  let U1 := Finset.Icc (-R1 - 3) R1
  let U2 := Finset.Icc (-R2 - 3) R2
  let U3 := Finset.Icc (-R3 - 3) R3
  have hU1_sub : U1 ⊆ U := by intro u hu; simp only [U1, U, Finset.mem_Icc] at hu ⊢; omega
  have hU2_sub : U2 ⊆ U := by intro u hu; simp only [U2, U, Finset.mem_Icc] at hu ⊢; omega
  have hU3_sub : U3 ⊆ U := by intro u hu; simp only [U3, U, Finset.mem_Icc] at hu ⊢; omega
  -- Pointwise integer inequality for any y : ℕ and b1, b2, b3 ∈ {0, 1}:
  have hff_pt : ∀ (y : ℕ) (b1 b2 b3 : Prop) [Decidable b1] [Decidable b2] [Decidable b3],
      2 * ((if b1 then (y : ℤ) - 1 else 0) + (if b2 then (y : ℤ) - 2 else 0) + (if b3 then (y : ℤ) - 3 else 0)) ≤
      ((y * (y - 1) : ℕ) : ℤ) := by
    intro y b1 b2 b3 _ _ _
    have hcases : (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) ∨ 4 ≤ y := by omega
    rcases hcases with (rfl | rfl | rfl | rfl) | hy4
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · have h1 : ((y * (y - 1) : ℕ) : ℤ) = (y : ℤ) * ((y : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h1]
      have hyz : (4 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy4
      split_ifs <;> nlinarith
  have hff_sum :
      2 * (∑ u ∈ U1, ((winY A0 u : ℤ) - 1) + ∑ u ∈ U2, ((winY A0 u : ℤ) - 2) + ∑ u ∈ U3, ((winY A0 u : ℤ) - 3)) ≤
      ((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hrew : ∀ (V : Finset ℤ) (hV : V ⊆ U) (c : ℤ),
        ∑ u ∈ V, ((winY A0 u : ℤ) - c) = ∑ u ∈ U, if u ∈ V then ((winY A0 u : ℤ) - c) else 0 := by
      intro V hV c; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hV]
    rw [hrew U1 hU1_sub 1, hrew U2 hU2_sub 2, hrew U3 hU3_sub 3,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun u _ => hff_pt (winY A0 u) (u ∈ U1) (u ∈ U2) (u ∈ U3))
  -- Lower bound ∑_{u ∈ U_l} winY A0 u ≥ 4 * #{(a,b) ∈ A0^2 | a ≠ b ∧ |bin a - bin b| ≤ k_l - 1}
  have hwin_band : ∀ (k : ℕ) (hk : 1 ≤ k) (Rk : ℤ),
      Rk = min (D : ℤ) ((k * D / 32 + 5 : ℕ) : ℤ) →
      4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
        (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
         else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ k - 1)).card : ℤ) ≤
      ∑ u ∈ Finset.Icc (-Rk - 3) Rk, (winY A0 u : ℤ) := by
    intro k hk Rk hRk
    let Vk := Finset.Icc (-Rk - 3) Rk
    let Pairs := (A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ k - 1)
    let Ek := (diffSet A0).filter (fun d => -Rk ≤ d ∧ d ≤ Rk)
    -- Every p ∈ Pairs maps injectively (by Sidon!) into Ek
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) (Pairs : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      simp only [Pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      dsimp only at heq
      have hsum : p.1 + q.2 = q.1 + p.2 := by omega
      rcases hA p.1 hp.1.1 q.1 hq.1.1 q.2 hq.1.2 p.2 hp.1.2 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2.symm
      · exfalso; exact hp.2.1 h1
    have hmap : ∀ p ∈ Pairs, (p.1 : ℤ) - (p.2 : ℤ) ∈ Ek := by
      intro p hp
      simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Ek, Finset.mem_filter, diffSet, Finset.mem_image, Finset.mem_product]
      refine ⟨⟨p, ⟨hp.1, hp.2.1⟩, rfl⟩, ?_⟩
      -- Bound |(p.1 : ℤ) - (p.2 : ℤ)| ≤ min D (k * D / 32 + 5)
      have haD := hD p.1 hp.1.1
      have hbD := hD p.2 hp.1.2
      have hba := (bin32_eq_iff hD_pos haD (bin32 D p.1)).mp rfl
      have hbb := (bin32_eq_iff hD_pos hbD (bin32 D p.2)).mp rfl
      set ia := (bin32 D p.1).1
      set ib := (bin32 D p.2).1
      have hia : ia * D ≤ 32 * p.1 := (cut32_le_iff (bin32 D p.1).2).mp hba.1
      have hib : ib * D ≤ 32 * p.2 := (cut32_le_iff (bin32 D p.2).2).mp hbb.1
      have hia_hi : 32 * p.1 ≤ (ia + 1) * D := by
        by_cases h31 : ia < 31
        · have hnot : ¬ cut32 D (ia + 1) ≤ p.1 := by omega
          rw [cut32_le_iff (by omega : ia + 1 < 32)] at hnot; omega
        · have : ia = 31 := by have := (bin32 D p.1).2; omega
          rw [this]; omega
      have hib_hi : 32 * p.2 ≤ (ib + 1) * D := by
        by_cases h31 : ib < 31
        · have hnot : ¬ cut32 D (ib + 1) ≤ p.2 := by omega
          rw [cut32_le_iff (by omega : ib + 1 < 32)] at hnot; omega
        · have : ib = 31 := by have := (bin32 D p.2).2; omega
          rw [this]; omega
      have hdiff_idx : (if ia ≤ ib then ib - ia else ia - ib) ≤ k - 1 := hp.2.2
      have h32_bound : 32 * (if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2) ≤ k * D := by
        by_cases h1 : p.1 ≤ p.2
        · rw [if_pos h1]
          have hib_ge_ia : ia ≤ ib ∨ ib < ia := le_or_gt ia ib
          rcases hib_ge_ia with hle | hgt
          · have hsub : ib - ia ≤ k - 1 := by simpa [if_pos hle] using hdiff_idx
            have hmul : (ib + 1 - ia) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
            have hmul_eq : (ib + 1 - ia) * D + ia * D = (ib + 1) * D := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          · have : 32 * p.2 ≤ (ib + 1) * D := hib_hi
            have : (ib + 1) * D ≤ ia * D := Nat.mul_le_mul_right D (by omega)
            omega
        · rw [if_neg h1]
          have hia_ge_ib : ib ≤ ia ∨ ia < ib := le_or_gt ib ia
          rcases hia_ge_ib with hle | hgt
          · have hsub : ia - ib ≤ k - 1 := by
              by_cases heq : ia = ib
              · omega
              · have hnot : ¬ ia ≤ ib := by omega
                simpa [if_neg hnot] using hdiff_idx
            have hmul : (ia + 1 - ib) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
            have hmul_eq : (ia + 1 - ib) * D + ib * D = (ia + 1) * D := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          · have : (ia + 1) * D ≤ ib * D := Nat.mul_le_mul_right D (by omega)
            omega
      have habs_le : (if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2) ≤ k * D / 32 :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 32)).mpr (by rw [mul_comm]; exact h32_bound)
      rw [hRk]
      split_ifs at habs_le <;> omega
    have hP_le_Ek : Pairs.card ≤ Ek.card := Finset.card_le_card_of_injOn _ hmap hinj
    -- Now each d ∈ Ek contributes 4 windows u ∈ {d - 3, d - 2, d - 1, d} ⊆ Vk
    have hsum_Ek : 4 * Ek.card ≤ ∑ u ∈ Vk, winY A0 u := by
      have hexp : ∑ u ∈ Vk, winY A0 u = ∑ d ∈ diffSet A0, (Vk.filter (fun u => u ≤ d ∧ d ≤ u + 3)).card := by
        have h1 : ∑ u ∈ Vk, winY A0 u = ∑ u ∈ Vk, ∑ d ∈ diffSet A0, if u ≤ d ∧ d ≤ u + 3 then 1 else 0 := by
          apply Finset.sum_congr rfl; intro u _; dsimp [winY]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hexp]
      calc 4 * Ek.card = ∑ _d ∈ Ek, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ Ek, (Vk.filter (fun u => u ≤ d ∧ d ≤ u + 3)).card := by
            apply Finset.sum_le_sum
            intro d hd
            simp only [Ek, Finset.mem_filter] at hd
            have hsub : Finset.Icc (d - 3) d ⊆ Vk.filter (fun u => u ≤ d ∧ d ≤ u + 3) := by
              intro u hu
              simp only [Vk, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
              omega
            have hc := Finset.card_le_card hsub
            rw [Int.card_Icc] at hc
            omega
        _ ≤ ∑ d ∈ diffSet A0, (Vk.filter (fun u => u ≤ d ∧ d ≤ u + 3)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hnat : 4 * Pairs.card ≤ ∑ u ∈ Vk, winY A0 u := (Nat.mul_le_mul_left 4 hP_le_Ek).trans hsum_Ek
    have hz : ((4 * Pairs.card : ℕ) : ℤ) ≤ ((∑ u ∈ Vk, winY A0 u : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hz; exact hz
  -- Rewrite Pairs.card + diagonal ≥ ∑_{|i-j| ≤ k-1} bin_i * bin_j - n
  have hpairs_ge : ∀ (k : ℕ) (hk : 1 ≤ k),
      (∑ i : Fin 32, ∑ j : Fin 32,
        if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ k - 1 then
          (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
        else 0) ≤
      ((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
        (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
         else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ k - 1)).card + A0.card := by
    intro k _
    let P_all := (A0 ×ˢ A0).filter (fun p =>
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ k - 1)
    let P_ne := P_all.filter (fun p => p.1 ≠ p.2)
    let P_eq := P_all.filter (fun p => p.1 = p.2)
    have hP_eq_le : P_eq.card ≤ A0.card := by
      have hsub : P_eq ⊆ A0.image (fun a => (a, a)) := by
        intro ⟨a, b⟩ h
        simp only [P_eq, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq] at h ⊢
        exact ⟨a, h.1.1.1, rfl, h.2⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hP_all_le : P_all.card ≤ P_ne.card + A0.card := by
      have hsub : P_all ⊆ P_ne ∪ P_eq := by
        intro p hp; rw [Finset.mem_union]
        exact (em (p.1 = p.2)).elim (fun e => Or.inr (Finset.mem_filter.mpr ⟨hp, e⟩))
          (fun ne => Or.inl (Finset.mem_filter.mpr ⟨hp, ne⟩))
      calc P_all.card ≤ (P_ne ∪ P_eq).card := Finset.card_le_card hsub
        _ ≤ P_ne.card + P_eq.card := Finset.card_union_le _ _
        _ ≤ P_ne.card + A0.card := Nat.add_le_add_left hP_eq_le _
    have hP_ne_eq : P_ne = (A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
        (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
         else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ k - 1) := by
      ext p; simp only [P_ne, P_all, Finset.mem_filter]; tauto
    have hP_all_eq : P_all.card =
        ∑ i : Fin 32, ∑ j : Fin 32,
          if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ k - 1 then
            (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
          else 0 := by
      -- Partition P_all by (bin32 D p.1, bin32 D p.2)
      have h1 : P_all.card =
          ∑ ij : Fin 32 × Fin 32, (P_all.filter (fun p => bin32 D p.1 = ij.1 ∧ bin32 D p.2 = ij.2)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hxy (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
      rw [h1, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hcond : (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ k - 1
      · rw [if_pos hcond]
        have hEq : P_all.filter (fun p => bin32 D p.1 = i ∧ bin32 D p.2 = j) =
            (A0.filter (fun a => bin32 D a = i)) ×ˢ (A0.filter (fun a => bin32 D a = j)) := by
          ext ⟨a, b⟩
          simp only [P_all, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨ha, hb⟩, _⟩, hbi, hbj⟩; exact ⟨⟨ha, hbi⟩, ⟨hb, hbj⟩⟩
          · rintro ⟨⟨ha, hbi⟩, ⟨hb, hbj⟩⟩; refine ⟨⟨⟨ha, hb⟩, ?_⟩, hbi, hbj⟩; rwa [hbi, hbj]
        rw [hEq, Finset.card_product]
      · rw [if_neg hcond]
        have hEq : P_all.filter (fun p => bin32 D p.1 = i ∧ bin32 D p.2 = j) = ∅ := by
          ext ⟨a, b⟩; simp only [P_all, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hc⟩, hbi, hbj⟩; rw [hbi, hbj] at hc; exact hcond hc
        rw [hEq, Finset.card_empty]
    rw [← hP_all_eq, ← hP_ne_eq]; exact hP_all_le
  -- Combine all 3 bands k = 27, 13, 4
  have hb1 := hwin_band 27 (by omega) R1 rfl
  have hb2 := hwin_band 13 (by omega) R2 rfl
  have hb3 := hwin_band 4 (by omega) R3 rfl
  have hp1 := hpairs_ge 27 (by omega)
  have hp2 := hpairs_ge 13 (by omega)
  have hp3 := hpairs_ge 4 (by omega)
  -- Bound U_l.card = 2*R_l + 4 ≤ 2 * (k_l * D / 32) + 14
  have hcard_U : ∀ (R : ℤ), 0 ≤ R → ((Finset.Icc (-R - 3) R).card : ℤ) = 2 * R + 4 := by
    intro R hR; rw [Int.card_Icc]; omega
  have hR1_nn : 0 ≤ R1 := by dsimp [R1]; omega
  have hR2_nn : 0 ≤ R2 := by dsimp [R2]; omega
  have hR3_nn : 0 ≤ R3 := by dsimp [R3]; omega
  have hU1_card : (U1.card : ℤ) ≤ 2 * ((27 * D / 32 : ℕ) : ℤ) + 14 := by
    have := hcard_U R1 hR1_nn; dsimp [U1, R1] at this ⊢; omega
  have hU2_card : (U2.card : ℤ) ≤ 2 * ((13 * D / 32 : ℕ) : ℤ) + 14 := by
    have := hcard_U R2 hR2_nn; dsimp [U2, R2] at this ⊢; omega
  have hU3_card : (U3.card : ℤ) ≤ 2 * ((4 * D / 32 : ℕ) : ℤ) + 14 := by
    have := hcard_U R3 hR3_nn; dsimp [U3, R3] at this ⊢; omega
  -- Convert chain to ℝ and finish by linear arithmetic
  have hchain_r :
      ((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℝ) ≤
      4 * ∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
        else 0 := by
    have hr : ((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℝ) ≤
        ((4 * ∑ r ∈ Finset.range (S.card - 1),
          if h : r + 1 < S.card then
            e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩)
          else 0 : ℕ) : ℝ) := by exact_mod_cast hchain_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sum] at hr
    have hcongr :
        ∑ r ∈ Finset.range (S.card - 1),
          ((if h : r + 1 < S.card then
            e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩)
          else 0 : ℕ) : ℝ) =
        ∑ r ∈ Finset.range (S.card - 1),
          if h : r + 1 < S.card then
            (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
          else 0 := by
      apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp
    rw [hcongr] at hr
    rw [Nat.cast_sum]
    exact hr
  -- Rewrite ∑_i ∑_j B_int i j * c_i * c_j = 4 * (sum1 + sum2 + sum3)
  have hB_split :
      ∑ i : Fin 32, ∑ j : Fin 32,
        (B_int i j : ℝ) * ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
          ((A0.filter (fun a => bin32 D a = j)).card : ℝ) =
      4 * (((∑ i : Fin 32, ∑ j : Fin 32,
              if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 26 then
                (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
              else 0 : ℕ) : ℝ) +
           ((∑ i : Fin 32, ∑ j : Fin 32,
              if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 12 then
                (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
              else 0 : ℕ) : ℝ) +
           ((∑ i : Fin 32, ∑ j : Fin 32,
              if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 3 then
                (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
              else 0 : ℕ) : ℝ)) := by
    push_cast
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold B_int
    dsimp only
    split_ifs <;> push_cast <;> ring
  have hdiv32_le : ∀ k : ℕ, ((k * D / 32 : ℕ) : ℝ) ≤ (k : ℝ) * (D : ℝ) / 32 := by
    intro k
    have h1 : (k * D / 32) * 32 ≤ k * D := Nat.div_mul_le_self (k * D) 32
    have hr : ((k * D / 32 : ℕ) : ℝ) * 32 ≤ (k : ℝ) * (D : ℝ) := by
      have h2 : (((k * D / 32) * 32 : ℕ) : ℝ) ≤ ((k * D : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; exact h2
    linarith
  have hff_sum_r :
      2 * ((∑ u ∈ U1, (winY A0 u : ℝ) - (U1.card : ℝ)) +
           (∑ u ∈ U2, (winY A0 u : ℝ) - 2 * (U2.card : ℝ)) +
           (∑ u ∈ U3, (winY A0 u : ℝ) - 3 * (U3.card : ℝ))) ≤
      ((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℝ) := by
    have hz :
        2 * (((∑ u ∈ U1, (winY A0 u : ℤ)) - (U1.card : ℤ)) +
             ((∑ u ∈ U2, (winY A0 u : ℤ)) - 2 * (U2.card : ℤ)) +
             ((∑ u ∈ U3, (winY A0 u : ℤ)) - 3 * (U3.card : ℤ))) ≤
        ((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℤ) := by
      have hs1 : ∑ u ∈ U1, ((winY A0 u : ℤ) - 1) = (∑ u ∈ U1, (winY A0 u : ℤ)) - (U1.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs2 : ∑ u ∈ U2, ((winY A0 u : ℤ) - 2) = (∑ u ∈ U2, (winY A0 u : ℤ)) - 2 * (U2.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hs3 : ∑ u ∈ U3, ((winY A0 u : ℤ) - 3) = (∑ u ∈ U3, (winY A0 u : ℤ)) - 3 * (U3.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hs1, hs2, hs3] at hff_sum
      exact hff_sum
    have hr :
        ((2 * (((∑ u ∈ U1, (winY A0 u : ℤ)) - (U1.card : ℤ)) +
               ((∑ u ∈ U2, (winY A0 u : ℤ)) - 2 * (U2.card : ℤ)) +
               ((∑ u ∈ U3, (winY A0 u : ℤ)) - 3 * (U3.card : ℤ))) : ℤ) : ℝ) ≤
        ((((∑ u ∈ U, winY A0 u * (winY A0 u - 1) : ℕ) : ℤ)) : ℝ) := by exact_mod_cast hz
    rw [Int.cast_natCast] at hr
    push_cast at hr ⊢
    exact hr
  have hb1_r : 4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 26)).card : ℝ) ≤ ∑ u ∈ U1, (winY A0 u : ℝ) := by
    have hr : ((4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 26)).card : ℤ) : ℤ) : ℝ) ≤
      ((∑ u ∈ U1, (winY A0 u : ℤ) : ℤ) : ℝ) := by exact_mod_cast hb1
    push_cast at hr; exact hr
  have hb2_r : 4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 12)).card : ℝ) ≤ ∑ u ∈ U2, (winY A0 u : ℝ) := by
    have hr : ((4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 12)).card : ℤ) : ℤ) : ℝ) ≤
      ((∑ u ∈ U2, (winY A0 u : ℤ) : ℤ) : ℝ) := by exact_mod_cast hb2
    push_cast at hr; exact hr
  have hb3_r : 4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 3)).card : ℝ) ≤ ∑ u ∈ U3, (winY A0 u : ℝ) := by
    have hr : ((4 * (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 3)).card : ℤ) : ℤ) : ℝ) ≤
      ((∑ u ∈ U3, (winY A0 u : ℤ) : ℤ) : ℝ) := by exact_mod_cast hb3
    push_cast at hr; exact hr
  have hp1_r : ((∑ i : Fin 32, ∑ j : Fin 32,
      if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 26 then
        (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
      else 0 : ℕ) : ℝ) ≤ (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 26)).card : ℝ) + (A0.card : ℝ) := by
    exact_mod_cast hp1
  have hp2_r : ((∑ i : Fin 32, ∑ j : Fin 32,
      if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 12 then
        (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
      else 0 : ℕ) : ℝ) ≤ (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 12)).card : ℝ) + (A0.card : ℝ) := by
    exact_mod_cast hp2
  have hp3_r : ((∑ i : Fin 32, ∑ j : Fin 32,
      if (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) ≤ 3 then
        (A0.filter (fun a => bin32 D a = i)).card * (A0.filter (fun a => bin32 D a = j)).card
      else 0 : ℕ) : ℝ) ≤ (((A0 ×ˢ A0).filter (fun p => p.1 ≠ p.2 ∧
      (if (bin32 D p.1).1 ≤ (bin32 D p.2).1 then (bin32 D p.2).1 - (bin32 D p.1).1
       else (bin32 D p.1).1 - (bin32 D p.2).1) ≤ 3)).card : ℝ) + (A0.card : ℝ) := by
    exact_mod_cast hp3
  have hU1_r : (U1.card : ℝ) ≤ 2 * (27 * (D : ℝ) / 32) + 14 := by
    have h1 : (U1.card : ℝ) ≤ 2 * ((27 * D / 32 : ℕ) : ℝ) + 14 := by exact_mod_cast hU1_card
    have h2 := hdiv32_le 27; push_cast at h2; linarith
  have hU2_r : (U2.card : ℝ) ≤ 2 * (13 * (D : ℝ) / 32) + 14 := by
    have h1 : (U2.card : ℝ) ≤ 2 * ((13 * D / 32 : ℕ) : ℝ) + 14 := by exact_mod_cast hU2_card
    have h2 := hdiv32_le 13; push_cast at h2; linarith
  have hU3_r : (U3.card : ℝ) ≤ 2 * (4 * (D : ℝ) / 32) + 14 := by
    have h1 : (U3.card : ℝ) ≤ 2 * ((4 * D / 32 : ℕ) : ℝ) + 14 := by exact_mod_cast hU3_card
    have h2 := hdiv32_le 4; push_cast at h2; linarith
  rw [hB_split]
  linarith

/-! ## Section 5: Certified 32×32 Integer Schur Test & Headline Universal Lower Bound -/

/-- Certified numerator table `H_num[p] = 10 * H_p` for `p ∈ Fin 32`. -/
def H_num (p : Fin 32) : ℕ :=
  match p.1 with
  | 0 => 209 | 1 => 139 | 2 => 111 | 3 => 95 | 4 => 85 | 5 => 77 | 6 => 71 | 7 => 66
  | 8 => 62  | 9 => 58  | 10 => 55 | 11 => 53 | 12 => 50 | 13 => 48 | 14 => 46
  | _ => 45

/-- Optimal rounding integer `j_int[p] = ⌊H_p + 1/2⌋` for `p ∈ Fin 32`. -/
def j_int (p : Fin 32) : ℕ :=
  match p.1 with
  | 0 => 21 | 1 => 14 | 2 => 11 | 3 => 10 | 4 => 9 | 5 => 8 | 6 => 7 | 7 => 7
  | 8 => 6  | 9 => 6  | 10 => 6 | _ => 5

/-- Exact scaled quadratic envelope `K_10[p] = 10 * (2 * j_p * H_p - j_p^2)`. -/
def K_10 (p : Fin 32) : ℕ :=
  2 * j_int p * H_num p - 10 * j_int p * j_int p

/-- Certified symmetric positive Schur weight vector `W_int[i]` for `i ∈ Fin 32`. -/
def W_int (i : Fin 32) : ℕ :=
  match min i.1 (31 - i.1) with
  | 0 => 1100 | 1 => 827 | 2 => 721 | 3 => 659 | 4 => 620 | 5 => 588 | 6 => 567 | 7 => 550
  | 8 => 536  | 9 => 525 | 10 => 517 | 11 => 510 | 12 => 503 | 13 => 502 | _ => 500

/-- Symmetric bin-sum index `p_idx i j = min (i + j) (62 - (i + j))` in `Fin 32`. -/
def p_idx (i j : Fin 32) : Fin 32 :=
  ⟨min (i.1 + j.1) (62 - (i.1 + j.1)), by omega⟩

/-- Scaled kernel entry `M_100 i j = 10 * K_10(p_idx i j) + 2504 - 100 * B_int i j`. -/
def M_100 (i j : Fin 32) : ℕ :=
  10 * K_10 (p_idx i j) + 2504 - 100 * B_int i j

/-- Scaled Schur right-hand side constant `R_32_100 = 80 * ∑ H_num - 13000 = 146200`. -/
def R_32_100 : ℕ := 146200

def fin32Sum (g : Fin 32 → ℕ) : ℕ :=
  (List.finRange 32).foldl (fun acc j => acc + g j) 0

lemma foldl_add_eq (l : List (Fin 32)) (g : Fin 32 → ℕ) (init : ℕ) :
    l.foldl (fun acc j => acc + g j) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc]

lemma fin32Sum_eq_sum (g : Fin 32 → ℕ) :
    fin32Sum g = ∑ j : Fin 32, g j := by
  unfold fin32Sum
  rw [foldl_add_eq, zero_add]
  have h : (Finset.univ : Finset (Fin 32)).val = (List.finRange 32 : Multiset (Fin 32)) := rfl
  rw [Finset.sum, h, Multiset.map_coe, Multiset.sum_coe]

lemma cert_H_ge_45 : ∀ p : Fin 32, 45 ≤ H_num p := by decide
lemma cert_H_antitone : ∀ p q : Fin 32, p ≤ q → H_num q ≤ H_num p := by decide
lemma cert_K_antitone : ∀ p q : Fin 32, p ≤ q → K_10 q ≤ K_10 p := by decide
lemma cert_K_ge_200 : ∀ p : Fin 32, 200 ≤ K_10 p := by decide
lemma cert_K_exact : ∀ p : Fin 32, 10 * j_int p * j_int p ≤ 2 * j_int p * H_num p := by decide
lemma cert_j_opt : ∀ p : Fin 32,
    (2 * H_num p ≤ 20 * j_int p + 10) ∧ (20 * j_int p ≤ 2 * H_num p + 10) := by decide
lemma cert_W_pos : ∀ i : Fin 32, 0 < W_int i := by decide
lemma cert_B_le_12 : ∀ i j : Fin 32, B_int i j ≤ 12 := by decide
lemma cert_R_eq_raw : 80 * fin32Sum H_num = R_32_100 + 13000 := by decide
lemma cert_R_eq : 80 * (∑ p : Fin 32, H_num p) = R_32_100 + 13000 := by
  rw [← fin32Sum_eq_sum]; exact cert_R_eq_raw
lemma cert_schur_rows_raw :
    ∀ i : Fin 32, fin32Sum (fun j => M_100 i j * W_int j) ≤ R_32_100 * W_int i := by decide
lemma cert_schur_rows :
    ∀ i : Fin 32, ∑ j : Fin 32, M_100 i j * W_int j ≤ R_32_100 * W_int i := by
  intro i; rw [← fin32Sum_eq_sum]; exact cert_schur_rows_raw i

/-- Pointwise quadratic gap inequality: `d^2 ≥ 2 * (H_num p / 10) * d - (K_10 p / 10) + e4 d`
for every `p : Fin 32` and every positive integer `d ≥ 1`. -/
lemma pointwise_gap_quad (p : Fin 32) {d : ℕ} (hd : 1 ≤ d) :
    2 * ((H_num p : ℝ) / 10) * (d : ℝ) - ((K_10 p : ℝ) / 10) + (e4 d : ℝ) ≤ (d : ℝ) ^ 2 := by
  have hK_eq : (K_10 p : ℝ) = 2 * (j_int p : ℝ) * (H_num p : ℝ) - 10 * (j_int p : ℝ) ^ 2 := by
    unfold K_10
    have hle := cert_K_exact p
    rw [Nat.cast_sub hle]; push_cast; ring
  have hH45 : (45 : ℝ) ≤ (H_num p : ℝ) := by exact_mod_cast cert_H_ge_45 p
  have hj_opt := cert_j_opt p
  have hj1 : 2 * (H_num p : ℝ) ≤ 20 * (j_int p : ℝ) + 10 := by exact_mod_cast hj_opt.1
  have hj2 : 20 * (j_int p : ℝ) ≤ 2 * (H_num p : ℝ) + 10 := by exact_mod_cast hj_opt.2
  -- For every natural m : 2 * (H/10) * m - m^2 ≤ K/10, i.e. the integer quadratic
  -- m ↦ 2*(H/10)*m - m^2 is maximized at the nearest integer j = j_int p to H/10.
  have hk_sq_gen : ∀ k : ℕ, ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← Nat.cast_pow, Nat.pow_two]
      exact_mod_cast Nat.le_mul_of_pos_right k hk
  have hmax : ∀ m : ℕ, 2 * ((H_num p : ℝ) / 10) * (m : ℝ) - (m : ℝ) ^ 2 ≤ (K_10 p : ℝ) / 10 := by
    intro m
    rw [hK_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    by_cases hmj : j_int p ≤ m
    · -- m = j + k with k ≥ 0: 2*H*k ≤ (20*j + 10)*k ≤ 20*j*k + 10*k^2
      have hk_nn : (0 : ℝ) ≤ ((m - j_int p : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk_sq := hk_sq_gen (m - j_int p)
      have hM : (m : ℝ) = (j_int p : ℝ) + ((m - j_int p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmj]; ring
      have h1 := mul_le_mul_of_nonneg_right hj1 hk_nn
      rw [hM] at ⊢
      nlinarith
    · -- j = m + k with k ≥ 0: 20*m*k ≤ 2*H*k + 10*k - 20*k^2 ≤ 2*H*k - 10*k^2
      have hjm : m ≤ j_int p := by omega
      have hk_nn : (0 : ℝ) ≤ ((j_int p - m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk_sq := hk_sq_gen (j_int p - m)
      have hJ : (j_int p : ℝ) = (m : ℝ) + ((j_int p - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjm]; ring
      have h1 := mul_le_mul_of_nonneg_right hj2 hk_nn
      rw [hJ] at h1 ⊢
      nlinarith
  by_cases hd4 : d < 4
  · have h4 := hmax 4
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · unfold e4; norm_num at h4 ⊢; linarith
    · unfold e4; norm_num at h4 ⊢; linarith
    · unfold e4; norm_num at h4 ⊢; linarith
  · unfold e4
    rw [if_neg hd4]
    have hmd := hmax d
    simp only [Nat.cast_zero, add_zero]
    linarith

/-- Symmetric bin-sum index `gamma64 D x ∈ Fin 64` for `x ∈ [0, 2D]`, folded into `Fin 32`. -/
def symBin32 (D x : ℕ) : Fin 32 :=
  let m := min 63 (32 * x / D)
  ⟨min m (63 - m), by omega⟩

lemma symBin32_add_le {D a b : ℕ} (hD : 0 < D) (ha : a ≤ D) (hb : b ≤ D) :
    p_idx (bin32 D a) (bin32 D b) ≤ symBin32 D (a + b) := by
  set ia := (bin32 D a).1
  set ib := (bin32 D b).1
  set m := min 63 (32 * (a + b) / D)
  change min (ia + ib) (62 - (ia + ib)) ≤ min m (63 - m)
  have hba := (bin32_eq_iff hD ha (bin32 D a)).mp rfl
  have hbb := (bin32_eq_iff hD hb (bin32 D b)).mp rfl
  have hia_lo : ia * D ≤ 32 * a := (cut32_le_iff (bin32 D a).2).mp hba.1
  have hib_lo : ib * D ≤ 32 * b := (cut32_le_iff (bin32 D b).2).mp hbb.1
  have hm_lo : ia + ib ≤ m := by
    have h1 : (ia + ib) * D ≤ 32 * (a + b) := by nlinarith
    have h2 : ia + ib ≤ 32 * (a + b) / D := (Nat.le_div_iff_mul_le hD).mpr h1
    have h3 : ia + ib ≤ 62 := by have := (bin32 D a).2; have := (bin32 D b).2; omega
    omega
  have hm_hi : m ≤ ia + ib + 1 := by
    by_cases hboth : ia = 31 ∧ ib = 31
    · omega
    · have hlt_sum : 32 * (a + b) < (ia + ib + 2) * D := by
        have hba2 : a < cut32 D (ia + 1) := hba.2
        have hbb2 : b < cut32 D (ib + 1) := hbb.2
        have hia_hi : 32 * a ≤ (ia + 1) * D ∧ (ia < 31 → 32 * a < (ia + 1) * D) := by
          constructor
          · by_cases h31 : ia < 31
            · have hnot : ¬ cut32 D (ia + 1) ≤ a := by omega
              rw [cut32_le_iff (by omega : ia + 1 < 32)] at hnot; omega
            · have : ia = 31 := by have := (bin32 D a).2; omega
              rw [this]; omega
          · intro h31
            have hnot : ¬ cut32 D (ia + 1) ≤ a := by omega
            rw [cut32_le_iff (by omega : ia + 1 < 32)] at hnot; omega
        have hib_hi : 32 * b ≤ (ib + 1) * D ∧ (ib < 31 → 32 * b < (ib + 1) * D) := by
          constructor
          · by_cases h31 : ib < 31
            · have hnot : ¬ cut32 D (ib + 1) ≤ b := by omega
              rw [cut32_le_iff (by omega : ib + 1 < 32)] at hnot; omega
            · have : ib = 31 := by have := (bin32 D b).2; omega
              rw [this]; omega
          · intro h31
            have hnot : ¬ cut32 D (ib + 1) ≤ b := by omega
            rw [cut32_le_iff (by omega : ib + 1 < 32)] at hnot; omega
        have hia_lt : ia < 32 := (bin32 D a).2
        have hib_lt : ib < 32 := (bin32 D b).2
        have hmul_eq : (ia + ib + 2) * D = (ia + 1) * D + (ib + 1) * D := by ring
        by_cases h1 : ia < 31
        · have := hia_hi.2 h1; have := hib_hi.1; omega
        · have h2 : ib < 31 := by omega
          have := hia_hi.1; have := hib_hi.2 h2; omega
      have hdiv_lt : 32 * (a + b) / D < ia + ib + 2 := (Nat.div_lt_iff_lt_mul hD).mpr hlt_sum
      omega
  omega

/-- AM–GM Schur test for the certified symmetric positive-weight matrix `M_100`. -/
lemma schur_amgm_32 (c : Fin 32 → ℝ) :
    ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c i * c j ≤
    (R_32_100 : ℝ) * ∑ i : Fin 32, (c i) ^ 2 := by
  have hsym : ∀ i j : Fin 32, M_100 i j = M_100 j i := by
    intro i j
    unfold M_100 p_idx B_int
    have hp : (⟨min (i.1 + j.1) (62 - (i.1 + j.1)), by omega⟩ : Fin 32) =
              ⟨min (j.1 + i.1) (62 - (j.1 + i.1)), by omega⟩ := Fin.ext (by dsimp; omega)
    have hd : (if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1) =
              (if j.1 ≤ i.1 then i.1 - j.1 else j.1 - i.1) := by split_ifs <;> omega
    rw [hp, hd]
  have hW_pos : ∀ i : Fin 32, (0 : ℝ) < (W_int i : ℝ) := fun i => by exact_mod_cast cert_W_pos i
  -- 2 * c i * c j ≤ c i ^ 2 * (W j / W i) + c j ^ 2 * (W i / W j)
  have h2 : 2 * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c i * c j ≤
      ∑ i : Fin 32, ∑ j : Fin 32,
        (M_100 i j : ℝ) * ((c i) ^ 2 * ((W_int j : ℝ) / (W_int i : ℝ)) +
                           (c j) ^ 2 * ((W_int i : ℝ) / (W_int j : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have hM_nn : (0 : ℝ) ≤ (M_100 i j : ℝ) := Nat.cast_nonneg _
    have hWi : (0 : ℝ) < (W_int i : ℝ) := hW_pos i
    have hWj : (0 : ℝ) < (W_int j : ℝ) := hW_pos j
    have hamgm : 2 * c i * c j ≤
        (c i) ^ 2 * ((W_int j : ℝ) / (W_int i : ℝ)) + (c j) ^ 2 * ((W_int i : ℝ) / (W_int j : ℝ)) := by
      have hsq : 0 ≤ (c i * (W_int j : ℝ) - c j * (W_int i : ℝ)) ^ 2 / ((W_int i : ℝ) * (W_int j : ℝ)) :=
        div_nonneg (sq_nonneg _) (mul_pos hWi hWj).le
      have hne1 : (W_int i : ℝ) ≠ 0 := ne_of_gt hWi
      have hne2 : (W_int j : ℝ) ≠ 0 := ne_of_gt hWj
      have heq :
          (c i) ^ 2 * ((W_int j : ℝ) / (W_int i : ℝ)) + (c j) ^ 2 * ((W_int i : ℝ) / (W_int j : ℝ)) - 2 * c i * c j =
          (c i * (W_int j : ℝ) - c j * (W_int i : ℝ)) ^ 2 / ((W_int i : ℝ) * (W_int j : ℝ)) := by
        field_simp; ring
      linarith
    nlinarith
  -- Split RHS into two equal halves by symmetry of M_100
  have hrhs_split :
      ∑ i : Fin 32, ∑ j : Fin 32,
        (M_100 i j : ℝ) * ((c i) ^ 2 * ((W_int j : ℝ) / (W_int i : ℝ)) +
                           (c j) ^ 2 * ((W_int i : ℝ) / (W_int j : ℝ))) =
      2 * ∑ i : Fin 32, ((c i) ^ 2 / (W_int i : ℝ)) * ∑ j : Fin 32, (M_100 i j : ℝ) * (W_int j : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst :
        ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * ((c i) ^ 2 * ((W_int j : ℝ) / (W_int i : ℝ))) =
        ∑ i : Fin 32, ((c i) ^ 2 / (W_int i : ℝ)) * ∑ j : Fin 32, (M_100 i j : ℝ) * (W_int j : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hsecond :
        ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * ((c j) ^ 2 * ((W_int i : ℝ) / (W_int j : ℝ))) =
        ∑ i : Fin 32, ((c i) ^ 2 / (W_int i : ℝ)) * ∑ j : Fin 32, (M_100 i j : ℝ) * (W_int j : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [hsym i j]; ring
    rw [hfirst, hsecond]; ring
  rw [hrhs_split] at h2
  have hrow_r : ∀ i : Fin 32,
      ∑ j : Fin 32, (M_100 i j : ℝ) * (W_int j : ℝ) ≤ (R_32_100 : ℝ) * (W_int i : ℝ) := by
    intro i
    have hnat := cert_schur_rows i
    have hr : ((∑ j : Fin 32, M_100 i j * W_int j : ℕ) : ℝ) ≤ ((R_32_100 * W_int i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; exact hr
  have h3 : ∑ i : Fin 32, ((c i) ^ 2 / (W_int i : ℝ)) * ∑ j : Fin 32, (M_100 i j : ℝ) * (W_int j : ℝ) ≤
      (R_32_100 : ℝ) * ∑ i : Fin 32, (c i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hWi := hW_pos i
    have h1 := mul_le_mul_of_nonneg_left (hrow_r i) (div_nonneg (sq_nonneg (c i)) hWi.le)
    have h2' : ((c i) ^ 2 / (W_int i : ℝ)) * ((R_32_100 : ℝ) * (W_int i : ℝ)) = (R_32_100 : ℝ) * (c i) ^ 2 := by
      have : (W_int i : ℝ) ≠ 0 := ne_of_gt hWi; field_simp
    linarith
  linarith

/-- Step-function dual gap lower bound combining `pointwise_gap_quad`, `band_e4_lower_32`,
and `schur_amgm_32` for any shifted Sidon set `A0 ⊆ [0, D]` with `0, D ∈ A0`, `D < 2 n^2`. -/
lemma Q_ge_25_of_small_diam {A0 : Finset ℕ} (hA : IsSidon (A0 : Set ℕ)) {D : ℕ}
    (h0 : 0 ∈ A0) (hD_mem : D ∈ A0) (hD : ∀ a ∈ A0, a ≤ D)
    (hn : 10 ^ 32 ≤ A0.card) (hD_lt : D < 2 * A0.card ^ 2) :
    (25 : ℝ) ≤ Q A0 := by
  let n := A0.card
  let S := A0 + A0
  have hne : A0.Nonempty := ⟨0, h0⟩
  have hS : S.Nonempty := hne.add hne
  have hD_ge : n * (n - 1) ≤ 2 * D := sidon_diam_lower hA hD
  have hD_pos : 0 < D := by
    have h1 : 100 ≤ n := by omega
    have h2 : 100 * 99 ≤ n * (n - 1) := Nat.mul_le_mul h1 (by omega)
    omega
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_card : 2 * S.card = n * (n + 1) := sidon_card_add A0 hA
  have hS_ge2 : 2 ≤ S.card := by nlinarith
  have hminS : S.min' hS = 0 := by
    apply le_antisymm
    · exact S.min'_le 0 (Finset.mem_add.mpr ⟨0, h0, 0, h0, rfl⟩)
    · exact Nat.zero_le _
  have hmaxS : S.max' hS = 2 * D := by
    apply le_antisymm
    · rcases Finset.mem_add.mp (S.max'_mem hS) with ⟨a, ha, b, hb, hab⟩
      have := hD a ha; have := hD b hb; omega
    · exact S.le_max' (2 * D) (Finset.mem_add.mpr ⟨D, hD_mem, D, hD_mem, by omega⟩)
  -- For each gap r < S.card - 1, choose evaluation index m_r ∈ Fin 32:
  -- if s_{r+1} ≤ D -> symBin32 D s_r; if D ≤ s_r -> symBin32 D s_{r+1};
  -- if s_r < D < s_{r+1} -> min (symBin32 D s_r) (symBin32 D s_{r+1}) (gives max H since H is antitone!)
  let mIdx : ℕ → Fin 32 := fun r =>
    if h : r + 1 < S.card then
      let s0 := sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩
      let s1 := sortedVal S ⟨r + 1, h⟩
      if s1 ≤ D then symBin32 D s0
      else if D ≤ s0 then symBin32 D s1
      else min (symBin32 D s0) (symBin32 D s1)
    else ⟨31, by omega⟩
  -- Pointwise gap bound summed over all r ∈ range (S.card - 1):
  have hgap_pt :
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then
          2 * ((H_num (mIdx r) : ℝ) / 10) *
            ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ) -
          ((K_10 (mIdx r) : ℝ) / 10) +
          (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
        else 0) ≤ gapSqSum S := by
    unfold gapSqSum
    apply Finset.sum_le_sum
    intro r _
    by_cases hlt : r + 1 < S.card
    · rw [dif_pos hlt, dif_pos hlt]
      have hd1 : 1 ≤ sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ := by
        have := sortedVal_strictMono S (show (⟨r, Nat.lt_of_succ_lt hlt⟩ : Fin S.card) < ⟨r + 1, hlt⟩ by
          change r < r + 1; omega)
        omega
      exact pointwise_gap_quad (mIdx r) hd1
    · rw [dif_neg hlt, dif_neg hlt]
  -- Step A: Lower bound ∑_r 2 * (H_num (mIdx r)/10) * d_r ≥ (4 * D / 32) * ∑_{p : Fin 32} (H_num p / 10)
  have hH_lower :
      (4 * (D : ℝ) / 32) * ∑ p : Fin 32, ((H_num p : ℝ) / 10) ≤
      ∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          2 * ((H_num (mIdx r) : ℝ) / 10) *
            ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
        else 0 := by
    -- Partition [0, 2D] into 64 bins [k * (D/32), (k+1) * (D/32)] with step value H_num (min k (63 - k)) / 10
    let stepH : Fin 64 → ℝ := fun k => (H_num ⟨min k.1 (63 - k.1), by omega⟩ : ℝ) / 10
    let binU : ℕ → ℝ := fun k => (k : ℝ) * ((D : ℝ) / 32)
    let binV : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * ((D : ℝ) / 32)
    -- For each gap r and each k < 64 with overlap > 0, stepH k ≤ H_num (mIdx r) / 10!
    have hgap_H_ge : ∀ r ∈ Finset.range (S.card - 1), ∀ (hlt : r + 1 < S.card),
        ∑ k : Fin 64,
          stepH k * overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℝ)
                            (sortedVal S ⟨r + 1, hlt⟩ : ℝ) (binU k.1) (binV k.1) ≤
        ((H_num (mIdx r) : ℝ) / 10) *
          ((sortedVal S ⟨r + 1, hlt⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩ : ℕ) : ℝ) := by
      intro r _ hlt
      set s0 := sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩
      set s1 := sortedVal S ⟨r + 1, hlt⟩
      have hs01 : s0 < s1 := sortedVal_strictMono S (show (⟨r, _⟩ : Fin S.card) < ⟨r + 1, hlt⟩ by
        change r < r + 1; omega)
      have hs01_r : (s0 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast hs01.le
      have hterm_le : ∀ k : Fin 64,
          stepH k * overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) ≤
          ((H_num (mIdx r) : ℝ) / 10) * overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) := by
        intro k
        by_cases hov : 0 < overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1)
        · apply mul_le_mul_of_nonneg_right _ (overlap_nonneg _ _ _ _)
          -- 0 < overlap => s0 < binV k = (k+1)*D/32 AND binU k = k*D/32 < s1
          have hpos : 0 < min (s1 : ℝ) (binV k.1) - max (s0 : ℝ) (binU k.1) := by
            unfold overlap at hov
            by_contra hle; push Not at hle; rw [max_eq_left hle] at hov; linarith
          have hs0_lt_V : (s0 : ℝ) < binV k.1 := by
            linarith [min_le_right (s1 : ℝ) (binV k.1), le_max_left (s0 : ℝ) (binU k.1)]
          have hU_lt_s1 : binU k.1 < (s1 : ℝ) := by
            linarith [min_le_left (s1 : ℝ) (binV k.1), le_max_right (s0 : ℝ) (binU k.1)]
          have h32_s0 : 32 * s0 < (k.1 + 1) * D := by
            have h1 : 32 * (s0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) * (D : ℝ) := by
              dsimp only [binV] at hs0_lt_V; linarith
            have h2 : ((32 * s0 : ℕ) : ℝ) < (((k.1 + 1) * D : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_mul]; push_cast at h1 ⊢; linarith
            exact_mod_cast h2
          have h32_s1 : k.1 * D < 32 * s1 := by
            have h1 : (k.1 : ℝ) * (D : ℝ) < 32 * (s1 : ℝ) := by
              dsimp only [binU] at hU_lt_s1; linarith
            have h2 : ((k.1 * D : ℕ) : ℝ) < ((32 * s1 : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_mul]; push_cast at h1 ⊢; linarith
            exact_mod_cast h2
          have hdiv_s0 : 32 * s0 / D ≤ k.1 := by
            have := (Nat.div_lt_iff_lt_mul hD_pos).mpr h32_s0; omega
          have hdiv_s1 : k.1 ≤ 32 * s1 / D :=
            (Nat.le_div_iff_mul_le hD_pos).mpr (le_of_lt h32_s1)
          -- Show mIdx r ≤ ⟨min k.1 (63 - k.1), _⟩ so H_num (min k (63-k)) ≤ H_num (mIdx r)!
          have hidx_le : mIdx r ≤ ⟨min k.1 (63 - k.1), by omega⟩ := by
            change (mIdx r).1 ≤ min k.1 (63 - k.1)
            dsimp only [mIdx]
            rw [dif_pos hlt]
            change (if s1 ≤ D then symBin32 D s0 else if D ≤ s0 then symBin32 D s1 else min (symBin32 D s0) (symBin32 D s1)).1 ≤
              min k.1 (63 - k.1)
            split_ifs with h1 h2
            · -- s1 ≤ D => k * D < 32 * s1 ≤ 32 * D => k ≤ 31, and 32*s0/D ≤ k ≤ 31
              have hk31 : k.1 ≤ 31 := by nlinarith
              dsimp only [symBin32]; omega
            · -- D ≤ s0 => 32 * D ≤ 32 * s0 < (k+1) * D => 32 ≤ k, and k ≤ 32*s1/D
              have hk32 : 32 ≤ k.1 := by nlinarith
              dsimp only [symBin32]; omega
            · -- s0 < D < s1: if k ≤ 31 then 32*s0/D ≤ k (and ≤ 31); if 32 ≤ k then k ≤ 32*s1/D
              have hmin_val : (min (symBin32 D s0) (symBin32 D s1)).1 =
                  min (symBin32 D s0).1 (symBin32 D s1).1 := rfl
              rw [hmin_val]
              dsimp only [symBin32]
              have hs0_lt32 : 32 * s0 / D ≤ 31 := by
                have : 32 * s0 < 32 * D := by omega
                have := (Nat.div_lt_iff_lt_mul hD_pos).mpr this; omega
              have hs1_ge32 : 32 ≤ 32 * s1 / D := by
                exact (Nat.le_div_iff_mul_le hD_pos).mpr (by omega)
              omega
          have hH_le : H_num ⟨min k.1 (63 - k.1), by omega⟩ ≤ H_num (mIdx r) :=
            cert_H_antitone _ _ hidx_le
          dsimp only [stepH]
          apply div_le_div_of_nonneg_right (by exact_mod_cast hH_le) (by norm_num)
        · have hzero : overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) = 0 :=
            le_antisymm (by push Not at hov; exact hov) (overlap_nonneg _ _ _ _)
          rw [hzero, mul_zero, mul_zero]
      calc ∑ k : Fin 64, stepH k * overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1)
          ≤ ∑ k : Fin 64, ((H_num (mIdx r) : ℝ) / 10) * overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) :=
            Finset.sum_le_sum (fun k _ => hterm_le k)
        _ = ((H_num (mIdx r) : ℝ) / 10) * ∑ k : Fin 64, overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((H_num (mIdx r) : ℝ) / 10) * ((s1 : ℝ) - (s0 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsum_fin :
                ∑ k : Fin 64, overlap (s0 : ℝ) (s1 : ℝ) (binU k.1) (binV k.1) =
                ∑ k ∈ Finset.range 64, overlap (s0 : ℝ) (s1 : ℝ) (binU k) (binV k) := by
              refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
              · intro k _; exact Finset.mem_range.mpr k.2
              · intro a _ b _ h; exact Fin.ext h
              · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
              · intro k _; rfl
            rw [hsum_fin]
            exact sum_overlap_disjoint_le_sub hs01_r
              (fun k _ => by dsimp only [binU, binV]; push_cast; linarith [div_nonneg hD_pos_r.le (by norm_num : (0 : ℝ) ≤ 32)])
              (fun k _ => by dsimp only [binU, binV]; exact le_refl _)
        _ = ((H_num (mIdx r) : ℝ) / 10) * ((s1 - s0 : ℕ) : ℝ) := by rw [Nat.cast_sub hs01.le]
    -- Sum over r and swap with k : Fin 64!
    have hswap_sum :
        ∑ k : Fin 64, stepH k * ((D : ℝ) / 32) ≤
        ∑ r ∈ Finset.range (S.card - 1),
          if h : r + 1 < S.card then
            ((H_num (mIdx r) : ℝ) / 10) *
              ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
          else 0 := by
      have hbin_eq : ∀ k : Fin 64,
          ∑ r ∈ Finset.range (S.card - 1),
            (if h : r + 1 < S.card then
              overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) (binU k.1) (binV k.1)
            else 0) = (D : ℝ) / 32 := by
        intro k
        have hsum := sum_overlap_gaps_eq hS
          (u := binU k.1) (v := binV k.1)
          (by rw [hminS]; dsimp only [binU]; simp only [Nat.cast_zero]; positivity)
          (by dsimp only [binU, binV]; push_cast; linarith [div_nonneg hD_pos_r.le (by norm_num : (0 : ℝ) ≤ 32)])
          (by rw [hmaxS]; dsimp only [binV]; push_cast
              have hk64 : (k.1 : ℝ) + 1 ≤ 64 := by exact_mod_cast (show k.1 + 1 ≤ 64 by omega)
              nlinarith)
        rw [hsum]
        dsimp only [binU, binV]; push_cast; ring
      calc ∑ k : Fin 64, stepH k * ((D : ℝ) / 32)
          = ∑ k : Fin 64, stepH k *
              ∑ r ∈ Finset.range (S.card - 1),
                (if h : r + 1 < S.card then
                  overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) (binU k.1) (binV k.1)
                else 0) := by
            apply Finset.sum_congr rfl; intro k _; rw [hbin_eq k]
        _ = ∑ r ∈ Finset.range (S.card - 1),
              ∑ k : Fin 64,
                stepH k *
                  (if h : r + 1 < S.card then
                    overlap (sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℝ) (sortedVal S ⟨r + 1, h⟩ : ℝ) (binU k.1) (binV k.1)
                  else 0) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ r ∈ Finset.range (S.card - 1),
              if h : r + 1 < S.card then
                ((H_num (mIdx r) : ℝ) / 10) *
                  ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
              else 0 := by
            apply Finset.sum_le_sum; intro r hr
            by_cases hlt : r + 1 < S.card
            · simp only [dif_pos hlt]; exact hgap_H_ge r hr hlt
            · simp [dif_neg hlt]
    -- Symmetry of stepH on Fin 64: ∑_{k : Fin 64} stepH k = 2 * ∑_{p : Fin 32} H_num p / 10
    have h64_eq : ∑ k : Fin 64, stepH k = 2 * ∑ p : Fin 32, ((H_num p : ℝ) / 10) := by
      have hsplit : ∑ k : Fin 64, stepH k =
          ∑ k ∈ Finset.range 64, (if hk : k < 64 then stepH ⟨k, hk⟩ else 0) := by
        refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_range.mpr k.2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
        · intro k _; simp [k.2]
      rw [hsplit]
      have hr64 : Finset.range 64 = Finset.range (32 + 32) := rfl
      rw [hr64, Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range 32, (if hk : k < 64 then stepH ⟨k, hk⟩ else 0) =
          ∑ p : Fin 32, ((H_num p : ℝ) / 10) := by
        refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp hk⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact congrArg Fin.val h
        · intro p _; exact ⟨p.1, Finset.mem_range.mpr p.2, Fin.ext rfl⟩
        · intro k hk
          have hk32 : k < 32 := Finset.mem_range.mp hk
          rw [dif_pos (by omega)]
          dsimp only [stepH]
          congr 3; apply Fin.ext; dsimp; omega
      have hright : ∑ k ∈ Finset.range 32, (if hk : 32 + k < 64 then stepH ⟨32 + k, hk⟩ else 0) =
          ∑ p : Fin 32, ((H_num p : ℝ) / 10) := by
        refine Finset.sum_bij (fun k hk => ⟨31 - k, by have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h; rw [Finset.mem_range] at ha hb
          have hv := congrArg Fin.val h; dsimp at hv; omega
        · intro p _; refine ⟨31 - p.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro k hk
          have hk32 : k < 32 := Finset.mem_range.mp hk
          rw [dif_pos (by omega)]
          dsimp only [stepH]
          congr 3; apply Fin.ext; dsimp; omega
      rw [hleft, hright]; ring
    have hmul2 :
        2 * ∑ r ∈ Finset.range (S.card - 1),
          (if h : r + 1 < S.card then
            ((H_num (mIdx r) : ℝ) / 10) *
              ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
          else 0) =
        ∑ r ∈ Finset.range (S.card - 1),
          (if h : r + 1 < S.card then
            2 * ((H_num (mIdx r) : ℝ) / 10) *
              ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
          else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
    rw [← hmul2]
    have hL : ∑ k : Fin 64, stepH k * ((D : ℝ) / 32) = (2 * (D : ℝ) / 32) * ∑ p : Fin 32, ((H_num p : ℝ) / 10) := by
      rw [← Finset.sum_mul, h64_eq]; ring
    linarith
  -- Step B: Upper bound ∑_r K_10 (mIdx r) / 10 ≤ (1/2) * ∑_{a,b ∈ A0} K_10 (p_idx (bin a) (bin b)) / 10 + (n + 2) * (K_10 0 / 10)
  have hK_upper :
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then ((K_10 (mIdx r) : ℝ) / 10) else 0) ≤
      (1 / 2 : ℝ) *
        (∑ i : Fin 32, ∑ j : Fin 32,
          ((K_10 (p_idx i j) : ℝ) / 10) *
            ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
            ((A0.filter (fun a => bin32 D a = j)).card : ℝ)) +
      ((n : ℝ) + 2) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by
    -- Split r ∈ range (S.card - 1) into left (s_{r+1} ≤ D), right (D ≤ s_r), and straddling (at most 1!)
    let R_left := (Finset.range (S.card - 1)).filter (fun r =>
      if h : r + 1 < S.card then sortedVal S ⟨r + 1, h⟩ ≤ D else False)
    let R_right := (Finset.range (S.card - 1)).filter (fun r =>
      if h : r + 1 < S.card then ¬ sortedVal S ⟨r + 1, h⟩ ≤ D ∧ D ≤ sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ else False)
    let R_mid := (Finset.range (S.card - 1)).filter (fun r =>
      if h : r + 1 < S.card then sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ < D ∧ D < sortedVal S ⟨r + 1, h⟩ else False)
    have hR_mid_le1 : R_mid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro r₁ hr₁ r₂ hr₂
      simp only [R_mid, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have h1 : r₁ + 1 < S.card := by omega
      have h2 : r₂ + 1 < S.card := by omega
      rw [dif_pos h1] at hr₁; rw [dif_pos h2] at hr₂
      by_contra hne_r
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · have hle : (⟨r₁ + 1, h1⟩ : Fin S.card) ≤ ⟨r₂, Nat.lt_of_succ_lt h2⟩ := by change r₁ + 1 ≤ r₂; omega
        have := (sortedVal_strictMono S).monotone hle; omega
      · have hle : (⟨r₂ + 1, h2⟩ : Fin S.card) ≤ ⟨r₁, Nat.lt_of_succ_lt h1⟩ := by change r₂ + 1 ≤ r₁; omega
        have := (sortedVal_strictMono S).monotone hle; omega
    -- Each r ∈ R_left maps injectively to s_r ∈ S \cap [0, D), and each r ∈ R_right maps injectively to s_{r+1} ∈ S \cap (D, 2D]
    -- so R_left and R_right charge DISJOINT elements of S!
    have hLR_sum :
        ∑ r ∈ R_left, ((K_10 (mIdx r) : ℝ) / 10) + ∑ r ∈ R_right, ((K_10 (mIdx r) : ℝ) / 10) ≤
        ∑ s ∈ S, ((K_10 (symBin32 D s) : ℝ) / 10) := by
      let S_lo := S.filter (fun s => s < D)
      let S_hi := S.filter (fun s => D < s)
      have hL_le : ∑ r ∈ R_left, ((K_10 (mIdx r) : ℝ) / 10) ≤ ∑ s ∈ S_lo, ((K_10 (symBin32 D s) : ℝ) / 10) := by
        have h1 : ∑ r ∈ R_left, ((K_10 (mIdx r) : ℝ) / 10) =
            ∑ r ∈ R_left, ((K_10 (symBin32 D (if h : r < S.card then sortedVal S ⟨r, h⟩ else 0)) : ℝ) / 10) := by
          apply Finset.sum_congr rfl; intro r hr
          simp only [R_left, Finset.mem_filter, Finset.mem_range] at hr
          have hlt : r + 1 < S.card := by omega
          have hlt0 : r < S.card := Nat.lt_of_succ_lt hlt
          rw [dif_pos hlt] at hr
          dsimp only [mIdx]; rw [dif_pos hlt, if_pos hr.2, dif_pos hlt0]
        rw [h1]
        have hinj : Set.InjOn (fun r => if h : r < S.card then sortedVal S ⟨r, h⟩ else 0) (R_left : Set ℕ) := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [R_left, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have h1' : r₁ < S.card := by omega
          have h2' : r₂ < S.card := by omega
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          exact congrArg Fin.val (sortedVal_injective S heq)
        rw [← Finset.sum_image (f := fun s => ((K_10 (symBin32 D s) : ℝ) / 10)) (fun a ha b hb h => hinj ha hb h)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs
          rw [Finset.mem_image] at hs
          rcases hs with ⟨r, hr, rfl⟩
          simp only [R_left, Finset.mem_filter, Finset.mem_range] at hr
          have hlt : r + 1 < S.card := by omega
          have hlt0 : r < S.card := Nat.lt_of_succ_lt hlt
          rw [dif_pos hlt] at hr
          rw [dif_pos hlt0]
          have hstrict := sortedVal_strictMono S (show (⟨r, hlt0⟩ : Fin S.card) < ⟨r + 1, hlt⟩ by change r < r + 1; omega)
          exact Finset.mem_filter.mpr ⟨sortedVal_mem S ⟨r, hlt0⟩, by omega⟩
        · intro _ _ _; positivity
      have hR_le : ∑ r ∈ R_right, ((K_10 (mIdx r) : ℝ) / 10) ≤ ∑ s ∈ S_hi, ((K_10 (symBin32 D s) : ℝ) / 10) := by
        have h1 : ∑ r ∈ R_right, ((K_10 (mIdx r) : ℝ) / 10) =
            ∑ r ∈ R_right, ((K_10 (symBin32 D (if h : r + 1 < S.card then sortedVal S ⟨r + 1, h⟩ else 0)) : ℝ) / 10) := by
          apply Finset.sum_congr rfl; intro r hr
          simp only [R_right, Finset.mem_filter, Finset.mem_range] at hr
          have hlt : r + 1 < S.card := by omega
          rw [dif_pos hlt] at hr
          dsimp only [mIdx]; rw [dif_pos hlt, if_neg hr.2.1, if_pos hr.2.2, dif_pos hlt]
        rw [h1]
        have hinj : Set.InjOn (fun r => if h : r + 1 < S.card then sortedVal S ⟨r + 1, h⟩ else 0) (R_right : Set ℕ) := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [R_right, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have h1' : r₁ + 1 < S.card := by omega
          have h2' : r₂ + 1 < S.card := by omega
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          have hv := congrArg Fin.val (sortedVal_injective S heq)
          dsimp at hv; omega
        rw [← Finset.sum_image (f := fun s => ((K_10 (symBin32 D s) : ℝ) / 10)) (fun a ha b hb h => hinj ha hb h)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs
          rw [Finset.mem_image] at hs
          rcases hs with ⟨r, hr, rfl⟩
          simp only [R_right, Finset.mem_filter, Finset.mem_range] at hr
          have hlt : r + 1 < S.card := by omega
          rw [dif_pos hlt] at hr
          rw [dif_pos hlt]
          exact Finset.mem_filter.mpr ⟨sortedVal_mem S ⟨r + 1, hlt⟩, by omega⟩
        · intro _ _ _; positivity
      have hdisj_S : Disjoint S_lo S_hi := by
        rw [Finset.disjoint_left]; intro s h1 h2; simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
      have hsub_S : S_lo ∪ S_hi ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc ∑ r ∈ R_left, ((K_10 (mIdx r) : ℝ) / 10) + ∑ r ∈ R_right, ((K_10 (mIdx r) : ℝ) / 10)
          ≤ ∑ s ∈ S_lo, ((K_10 (symBin32 D s) : ℝ) / 10) + ∑ s ∈ S_hi, ((K_10 (symBin32 D s) : ℝ) / 10) :=
            add_le_add hL_le hR_le
        _ = ∑ s ∈ S_lo ∪ S_hi, ((K_10 (symBin32 D s) : ℝ) / 10) := (Finset.sum_union hdisj_S).symm
        _ ≤ ∑ s ∈ S, ((K_10 (symBin32 D s) : ℝ) / 10) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_S (fun _ _ _ => by positivity)
    -- Bound full sum over range (S.card - 1) by R_left + R_right + R_mid
    have hcover : Finset.range (S.card - 1) ⊆ (R_left ∪ R_right) ∪ R_mid := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hlt : r + 1 < S.card := by omega
      simp only [Finset.mem_union, R_left, R_right, R_mid, Finset.mem_filter, Finset.mem_range, dif_pos hlt]
      by_cases h1 : sortedVal S ⟨r + 1, hlt⟩ ≤ D
      · exact Or.inl (Or.inl ⟨hr, h1⟩)
      · by_cases h2 : D ≤ sortedVal S ⟨r, Nat.lt_of_succ_lt hlt⟩
        · exact Or.inl (Or.inr ⟨hr, h1, h2⟩)
        · exact Or.inr ⟨hr, by omega, by omega⟩
    have hK_le0 : ∀ p : Fin 32, ((K_10 p : ℝ) / 10) ≤ ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := fun p =>
      div_le_div_of_nonneg_right (by exact_mod_cast cert_K_antitone ⟨0, by omega⟩ p (Nat.zero_le _)) (by norm_num)
    have htot_r :
        ∑ r ∈ Finset.range (S.card - 1), (if h : r + 1 < S.card then ((K_10 (mIdx r) : ℝ) / 10) else 0) ≤
        ∑ s ∈ S, ((K_10 (symBin32 D s) : ℝ) / 10) + ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by
      have h1 :
          ∑ r ∈ Finset.range (S.card - 1), (if h : r + 1 < S.card then ((K_10 (mIdx r) : ℝ) / 10) else 0) =
          ∑ r ∈ Finset.range (S.card - 1), ((K_10 (mIdx r) : ℝ) / 10) := by
        apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_range] at hr; rw [dif_pos (by omega)]
      rw [h1]
      have hsum_union_le : ∀ (A₁ A₂ : Finset ℕ) (g : ℕ → ℝ), (∀ x, 0 ≤ g x) →
          ∑ x ∈ A₁ ∪ A₂, g x ≤ ∑ x ∈ A₁, g x + ∑ x ∈ A₂, g x := by
        intro A₁ A₂ g hg
        have h := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := g)
        have hnn : 0 ≤ ∑ x ∈ A₁ ∩ A₂, g x := Finset.sum_nonneg (fun x _ => hg x)
        linarith
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hcover (f := fun r => ((K_10 (mIdx r) : ℝ) / 10))
        (fun _ _ _ => by positivity)
      have hun1 := hsum_union_le (R_left ∪ R_right) R_mid
        (fun r => ((K_10 (mIdx r) : ℝ) / 10)) (fun _ => by positivity)
      have hun2 := hsum_union_le R_left R_right
        (fun r => ((K_10 (mIdx r) : ℝ) / 10)) (fun _ => by positivity)
      have hmid_le : ∑ r ∈ R_mid, ((K_10 (mIdx r) : ℝ) / 10) ≤ ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by
        calc ∑ r ∈ R_mid, ((K_10 (mIdx r) : ℝ) / 10)
            ≤ ∑ _r ∈ R_mid, ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := Finset.sum_le_sum (fun r _ => hK_le0 _)
          _ = (R_mid.card : ℝ) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hR_mid_le1) (by positivity)
          _ = ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := one_mul _
      linarith
    -- Now bound 2 * ∑_{s ∈ S} K(symBin s) ≤ ∑_{a,b ∈ A0} K(p_idx (bin a) (bin b)) + n * K(0)
    have h2S :
        2 * ∑ s ∈ S, ((K_10 (symBin32 D s) : ℝ) / 10) ≤
        ∑ p ∈ A0 ×ˢ A0, ((K_10 (p_idx (bin32 D p.1) (bin32 D p.2)) : ℝ) / 10) +
        (n : ℝ) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by
      -- For every s ∈ S: either s = 2a (counted once in A0×A0, add one K(0)), or s = a+b with a ≠ b (counted twice in A0×A0)!
      have hfib_sum :
          ∑ p ∈ A0 ×ˢ A0, ((K_10 (symBin32 D (p.1 + p.2)) : ℝ) / 10) =
          ∑ s ∈ S, (((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)).card : ℝ) * ((K_10 (symBin32 D s) : ℝ) / 10) := by
        have hpart : A0 ×ˢ A0 = S.biUnion (fun s => (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)) := by
          ext ⟨a, b⟩; simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_add]
          constructor
          · rintro ⟨ha, hb⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ⟨ha, hb⟩, rfl⟩
          · rintro ⟨_, _, ⟨ha, hb⟩, _⟩; exact ⟨ha, hb⟩
        have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun s => (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)) := by
          intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]
        apply Finset.sum_congr rfl; intro s _
        have hcongr : ∑ p ∈ (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s), ((K_10 (symBin32 D (p.1 + p.2)) : ℝ) / 10) =
            ∑ _p ∈ (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s), ((K_10 (symBin32 D s) : ℝ) / 10) := by
          apply Finset.sum_congr rfl; intro p hp; rw [(Finset.mem_filter.mp hp).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      -- Each s ∈ S has fiber card ≥ 2 unless s ∈ A0.image (2 * ·), where fiber card ≥ 1
      let S_diag := A0.image (fun a => 2 * a)
      have hdiag_le : S_diag.card ≤ n := Finset.card_image_le
      have h2_le :
          2 * ∑ s ∈ S, ((K_10 (symBin32 D s) : ℝ) / 10) ≤
          ∑ s ∈ S, (((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = s)).card : ℝ) * ((K_10 (symBin32 D s) : ℝ) / 10) +
          ∑ s ∈ S_diag, ((K_10 (symBin32 D s) : ℝ) / 10) := by
        have hrew : ∑ s ∈ S_diag, ((K_10 (symBin32 D s) : ℝ) / 10) =
            ∑ s ∈ S, if s ∈ S_diag then ((K_10 (symBin32 D s) : ℝ) / 10) else 0 := by
          have hsub : S_diag ⊆ S := by
            intro s hs; rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
            exact Finset.mem_add.mpr ⟨a, ha, a, ha, by omega⟩
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        rw [hrew, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_le_sum; intro s hs
        rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
        by_cases hab : a = b
        · subst hab
          have hmem_d : a + a ∈ S_diag := Finset.mem_image.mpr ⟨a, ha, by omega⟩
          rw [if_pos hmem_d]
          have h1 : 1 ≤ ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = a + a)).card :=
            Finset.card_pos.mpr ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩⟩
          have h1r : (1 : ℝ) ≤ (((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = a + a)).card : ℝ) := by exact_mod_cast h1
          have hnn : (0 : ℝ) ≤ (K_10 (symBin32 D (a + a)) : ℝ) / 10 := by positivity
          nlinarith
        · have hsub2 : ({(a, b), (b, a)} : Finset (ℕ × ℕ)) ⊆ (A0 ×ˢ A0).filter (fun p => p.1 + p.2 = a + b) := by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, add_comm b a⟩
          have hpair_ne : ((a, b) : ℕ × ℕ) ≠ (b, a) := fun heq => hab (Prod.mk.inj heq).1
          have h2c : 2 ≤ ((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = a + b)).card := by
            calc 2 = ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card := (Finset.card_pair hpair_ne).symm
              _ ≤ _ := Finset.card_le_card hsub2
          have h2r : (2 : ℝ) ≤ (((A0 ×ˢ A0).filter (fun p => p.1 + p.2 = a + b)).card : ℝ) := by exact_mod_cast h2c
          have hnn : (0 : ℝ) ≤ (K_10 (symBin32 D (a + b)) : ℝ) / 10 := by positivity
          split_ifs <;> nlinarith
      have hdiag_sum : ∑ s ∈ S_diag, ((K_10 (symBin32 D s) : ℝ) / 10) ≤ (n : ℝ) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by
        calc ∑ s ∈ S_diag, ((K_10 (symBin32 D s) : ℝ) / 10)
            ≤ ∑ _s ∈ S_diag, ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := Finset.sum_le_sum (fun _ _ => hK_le0 _)
          _ = (S_diag.card : ℝ) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((K_10 ⟨0, by omega⟩ : ℝ) / 10) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_le) (by positivity)
      have hK_mono_ab :
          ∑ p ∈ A0 ×ˢ A0, ((K_10 (symBin32 D (p.1 + p.2)) : ℝ) / 10) ≤
          ∑ p ∈ A0 ×ˢ A0, ((K_10 (p_idx (bin32 D p.1) (bin32 D p.2)) : ℝ) / 10) := by
        apply Finset.sum_le_sum; intro p hp
        simp only [Finset.mem_product] at hp
        have hle := symBin32_add_le hD_pos (hD p.1 hp.1) (hD p.2 hp.2)
        exact div_le_div_of_nonneg_right (by exact_mod_cast cert_K_antitone _ _ hle) (by norm_num)
      linarith
    -- Group ∑_{p ∈ A0 × A0} K(p_idx (bin p.1) (bin p.2)) by bins (i, j)
    have hgroup :
        ∑ p ∈ A0 ×ˢ A0, ((K_10 (p_idx (bin32 D p.1) (bin32 D p.2)) : ℝ) / 10) =
        ∑ i : Fin 32, ∑ j : Fin 32,
          ((K_10 (p_idx i j) : ℝ) / 10) *
            ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
            ((A0.filter (fun a => bin32 D a = j)).card : ℝ) := by
      have hpart : A0 ×ˢ A0 = (Finset.univ : Finset (Fin 32 × Fin 32)).biUnion
          (fun ij => (A0.filter (fun a => bin32 D a = ij.1)) ×ˢ (A0.filter (fun a => bin32 D a = ij.2))) := by
        ext ⟨a, b⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
        exact ⟨fun ⟨ha, hb⟩ => ⟨(bin32 D a, bin32 D b), ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩, fun ⟨_, ⟨ha, _⟩, ⟨hb, _⟩⟩ => ⟨ha, hb⟩⟩
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 32 × Fin 32)) : Set (Fin 32 × Fin 32))
          (fun ij => (A0.filter (fun a => bin32 D a = ij.1)) ×ˢ (A0.filter (fun a => bin32 D a = ij.2))) := by
        intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hxy (Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.2.symm.trans h2.2.2))
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hconst : ∑ p ∈ (A0.filter (fun a => bin32 D a = i)) ×ˢ (A0.filter (fun a => bin32 D a = j)),
          ((K_10 (p_idx (bin32 D p.1) (bin32 D p.2)) : ℝ) / 10) =
          ∑ _p ∈ (A0.filter (fun a => bin32 D a = i)) ×ˢ (A0.filter (fun a => bin32 D a = j)),
            ((K_10 (p_idx i j) : ℝ) / 10) := by
        apply Finset.sum_congr rfl; intro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter] at hp
        rw [hp.1.2, hp.2.2]
      rw [hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      push_cast; ring
    set K0 : ℝ := (K_10 ⟨0, by omega⟩ : ℝ) / 10
    have hK0_nn : 0 ≤ K0 := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    rw [← hgroup]
    have hK0exp : ((n : ℝ) + 2) * K0 = (n : ℝ) * K0 + 2 * K0 := by ring
    have hnK0 : 0 ≤ (n : ℝ) * K0 := mul_nonneg hn_nn hK0_nn
    rw [hK0exp]
    linarith [h2S, htot_r, hK0_nn, hn_nn, hnK0]
  -- Step C: Combine hgap_pt, hH_lower, hK_upper, band_e4_lower_32, bin_l2_bound_32, schur_amgm_32!
  have hband := band_e4_lower_32 hA h0 hD_mem hD hD_pos
  have hgap_split :
      ∑ r ∈ Finset.range (S.card - 1),
        (if h : r + 1 < S.card then
          2 * ((H_num (mIdx r) : ℝ) / 10) *
            ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ) -
          ((K_10 (mIdx r) : ℝ) / 10) +
          (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
        else 0) =
      (∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          2 * ((H_num (mIdx r) : ℝ) / 10) *
            ((sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩ : ℕ) : ℝ)
        else 0) -
      (∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then ((K_10 (mIdx r) : ℝ) / 10) else 0) +
      (∑ r ∈ Finset.range (S.card - 1),
        if h : r + 1 < S.card then
          (e4 (sortedVal S ⟨r + 1, h⟩ - sortedVal S ⟨r, Nat.lt_of_succ_lt h⟩) : ℝ)
        else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
  rw [hgap_split] at hgap_pt
  -- Now relate to M_100 and R_32_100 via c_i = card(bin i) / n!
  have hsum_c : ∑ i : Fin 32, c32 A0 D i = 1 := sum_c32_eq_one hne D
  have hM_expand :
      ∑ i : Fin 32, ∑ j : Fin 32,
        ((K_10 (p_idx i j) : ℝ) / 10 - (B_int i j : ℝ)) * c32 A0 D i * c32 A0 D j + (2504 / 100 : ℝ) =
      (1 / 100 : ℝ) * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c32 A0 D i * c32 A0 D j := by
    have h1 : (2504 / 100 : ℝ) = ∑ i : Fin 32, ∑ j : Fin 32, (2504 / 100 : ℝ) * c32 A0 D i * c32 A0 D j := by
      have : ∑ i : Fin 32, ∑ j : Fin 32, (2504 / 100 : ℝ) * c32 A0 D i * c32 A0 D j =
          (2504 / 100 : ℝ) * (∑ i : Fin 32, c32 A0 D i) * (∑ j : Fin 32, c32 A0 D j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum]; ring
      rw [this, hsum_c]; ring
    conv_lhs => rw [h1]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    unfold M_100
    have hsub_le : 100 * B_int i j ≤ 10 * K_10 (p_idx i j) + 2504 := by
      have hK200 := cert_K_ge_200 (p_idx i j)
      have hB12 := cert_B_le_12 i j
      omega
    rw [Nat.cast_sub hsub_le]
    push_cast; ring
  have hR_eq_r :
      (4 * (D : ℝ) / 32) * ∑ p : Fin 32, ((H_num p : ℝ) / 10) - (130 * (D : ℝ) / 32) / 2 =
      (1 / 2 : ℝ) * ((R_32_100 : ℝ) / 3200) * (D : ℝ) := by
    have hr : (80 : ℝ) * ∑ p : Fin 32, (H_num p : ℝ) = (R_32_100 : ℝ) + 13000 := by
      have hnat := cert_R_eq
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this; exact this
    have hdiv : ∑ p : Fin 32, ((H_num p : ℝ) / 10) = (∑ p : Fin 32, (H_num p : ℝ)) / 10 :=
      by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv]
    have hSum : (∑ p : Fin 32, (H_num p : ℝ)) = ((R_32_100 : ℝ) + 13000) / 80 := by linarith [hr]
    rw [hSum]
    ring
  have hbin_sq_eq :
      ∑ i : Fin 32, ∑ j : Fin 32,
        ((K_10 (p_idx i j) : ℝ) / 10 - (B_int i j : ℝ)) * c32 A0 D i * c32 A0 D j =
      (1 / (n : ℝ) ^ 2) *
        (∑ i : Fin 32, ∑ j : Fin 32,
          ((K_10 (p_idx i j) : ℝ) / 10) *
            ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
            ((A0.filter (fun a => bin32 D a = j)).card : ℝ) -
         ∑ i : Fin 32, ∑ j : Fin 32,
          (B_int i j : ℝ) *
            ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
            ((A0.filter (fun a => bin32 D a = j)).card : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    unfold c32
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp; ring
  have hschur := schur_amgm_32 (c32 A0 D)
  have hl2 := bin_l2_bound_32 hA hD (by omega : 10000 ≤ A0.card) hD_lt
  have hK0_val : (K_10 ⟨0, by omega⟩ : ℝ) / 10 = 436.8 := by
    have h0 : K_10 (0 : Fin 32) = 4368 := by decide
    show ((K_10 (0 : Fin 32) : ℕ) : ℝ) / 10 = 436.8
    rw [h0]; norm_num
  -- Put everything together in terms of gapSqSum S / (n^2 / 2):
  have hgap_main :
      (2504 / 100 : ℝ) -
        ((R_32_100 : ℝ) / 3200) * (600 / Real.sqrt (Real.sqrt (n : ℝ))) -
        (2 * (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50)) / (n : ℝ) ^ 2 ≤
      (2 / (n : ℝ) ^ 2) * gapSqSum S := by
    have h1 :
        (1 / 2 : ℝ) * ((R_32_100 : ℝ) / 3200) * (D : ℝ) -
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 *
          ((1 / 100 : ℝ) * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c32 A0 D i * c32 A0 D j - (2504 / 100 : ℝ)) -
        (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50) ≤ gapSqSum S := by
      have hsub_eq :
          (1 / 2 : ℝ) * (n : ℝ) ^ 2 *
            ((1 / 100 : ℝ) * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c32 A0 D i * c32 A0 D j - (2504 / 100 : ℝ)) =
          (1 / 2 : ℝ) *
            (∑ i : Fin 32, ∑ j : Fin 32,
              ((K_10 (p_idx i j) : ℝ) / 10) *
                ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
                ((A0.filter (fun a => bin32 D a = j)).card : ℝ) -
             ∑ i : Fin 32, ∑ j : Fin 32,
              (B_int i j : ℝ) *
                ((A0.filter (fun a => bin32 D a = i)).card : ℝ) *
                ((A0.filter (fun a => bin32 D a = j)).card : ℝ)) := by
        rw [← hM_expand, add_sub_cancel_right, hbin_sq_eq]
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp
      rw [hsub_eq, ← hR_eq_r, ← hK0_val]
      linarith
    have h2 :
        (1 / 100 : ℝ) * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c32 A0 D i * c32 A0 D j ≤
        ((R_32_100 : ℝ) / 3200) * ((D : ℝ) / (n : ℝ) ^ 2 + 600 / Real.sqrt (Real.sqrt (n : ℝ))) := by
      have hR_nn : (0 : ℝ) ≤ (R_32_100 : ℝ) := by unfold R_32_100; norm_num
      have hstep1 :
          (1 / 100 : ℝ) * ∑ i : Fin 32, ∑ j : Fin 32, (M_100 i j : ℝ) * c32 A0 D i * c32 A0 D j ≤
          (1 / 100 : ℝ) * ((R_32_100 : ℝ) * ∑ i : Fin 32, (c32 A0 D i) ^ 2) :=
        mul_le_mul_of_nonneg_left hschur (by norm_num)
      have hstep2 :
          (1 / 100 : ℝ) * ((R_32_100 : ℝ) * ∑ i : Fin 32, (c32 A0 D i) ^ 2) =
          ((R_32_100 : ℝ) / 3200) * (32 * ∑ i : Fin 32, (c32 A0 D i) ^ 2) := by ring
      rw [hstep2] at hstep1
      exact hstep1.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
    have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hmul :
        (2 / (n : ℝ) ^ 2) *
          ((1 / 2 : ℝ) * ((R_32_100 : ℝ) / 3200) * (D : ℝ) -
           (1 / 2 : ℝ) * (n : ℝ) ^ 2 *
             (((R_32_100 : ℝ) / 3200) * ((D : ℝ) / (n : ℝ) ^ 2 + 600 / Real.sqrt (Real.sqrt (n : ℝ))) - (2504 / 100 : ℝ)) -
           (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50)) ≤
        (2 / (n : ℝ) ^ 2) * gapSqSum S := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2)
      linarith
    have hsimp :
        (2 / (n : ℝ) ^ 2) *
          ((1 / 2 : ℝ) * ((R_32_100 : ℝ) / 3200) * (D : ℝ) -
           (1 / 2 : ℝ) * (n : ℝ) ^ 2 *
             (((R_32_100 : ℝ) / 3200) * ((D : ℝ) / (n : ℝ) ^ 2 + 600 / Real.sqrt (Real.sqrt (n : ℝ))) - (2504 / 100 : ℝ)) -
           (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50)) =
        (2504 / 100 : ℝ) -
          ((R_32_100 : ℝ) / 3200) * (600 / Real.sqrt (Real.sqrt (n : ℝ))) -
          (2 * (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50)) / (n : ℝ) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp; ring
    linarith
  -- Finally, for n ≥ 10^32, √(√n) ≥ 10^8, so error < 0.0003 and (n/(n+1)) * 25.039 ≥ 25!
  have hn_ge_r : (10 ^ 32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_ge8 : (10 ^ 8 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    norm_num at hn_ge_r ⊢; linarith
  have herr1 : ((R_32_100 : ℝ) / 3200) * (600 / Real.sqrt (Real.sqrt (n : ℝ))) ≤ 1 / 100 := by
    have hR : (R_32_100 : ℝ) = 146200 := by unfold R_32_100; norm_num
    rw [hR]
    have h1 : 600 / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 600 / (10 ^ 8 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_ge8
    linarith
  have herr2 : (2 * (((n : ℝ) + 2) * 436.8 + 6 * (n : ℝ) + 50)) / (n : ℝ) ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith [hn_ge_r]
  have h2502 : (2502 / 100 : ℝ) ≤ (2 / (n : ℝ) ^ 2) * gapSqSum S := by linarith
  rw [Q_eq_gapSqSum_div]
  have hS_card_r : (S.card : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have hr := congrArg (Nat.cast (R := ℝ)) hS_card
    push_cast at hr; linarith
  have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by rw [hS_card_r]; positivity
  rw [le_div_iff₀ hS_pos_r, hS_card_r]
  have hgap_ge : (2502 / 100 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ gapSqSum S := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have : (2 / (n : ℝ) ^ 2) * gapSqSum S * ((n : ℝ) ^ 2 / 2) = gapSqSum S := by field_simp
    have hmul := mul_le_mul_of_nonneg_right h2502 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2)
    linarith
  nlinarith [hn_ge_r]

/-- **Theorem 2A (Explicit Finite-`n` Universal Lower Bound `Q A ≥ 25` for all `|A| ≥ 10^32`):**
For EVERY finite Sidon set `A ⊆ ℕ` of size `|A| ≥ 10^32`, `Q A ≥ 25`. -/
theorem erdos_153_universal_ge_25_explicit {A : Finset ℕ} (hA : IsSidon (A : Set ℕ))
    (hn : 10 ^ 32 ≤ A.card) : (25 : ℝ) ≤ Q A := by
  have hcard2 : 2 ≤ A.card := by omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hlarge : 2 * A.card ^ 2 ≤ A.max' hne - A.min' hne
  · exact Q_ge_25_of_large_diam hcard2 hA hlarge
  · obtain ⟨hcard0, hSid0, h0, hD_mem, hD_le, hQ_eq⟩ := sidon_shift_to_zero hne hA
    rw [← hQ_eq]
    have hlt' : A.max' hne - A.min' hne < 2 * (A.image (fun a => a - A.min' hne)).card ^ 2 := by
      rw [hcard0]; omega
    exact Q_ge_25_of_small_diam hSid0 h0 hD_mem hD_le (by omega) hlt'

/-- **Theorem 2B (First-Ever Lean 4 Universal Asymptotic Lower Bound on `Erdos153.f`):**
Eventually for all sufficiently large `n`, `25 ≤ f n`. -/
theorem erdos_153_universal_ge_25 : ∀ᶠ n in Filter.atTop, (25 : ℝ) ≤ f n := by
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ 32, fun n hn => ?_⟩
  unfold f
  obtain ⟨A_wit, hA_wit⟩ := exists_sidon_of_card n
  have : Nonempty {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)} := ⟨⟨A_wit, hA_wit⟩⟩
  refine le_ciInf fun A => ?_
  exact erdos_153_universal_ge_25_explicit A.2.2 (by rw [A.2.1]; exact hn)

/-- **Unified Headline Theorem for Erdős Problem #153**:
Bundles all four core mechanically verified results:
1. Universal asymptotic lower bound `∀ᶠ n in atTop, 25 ≤ f n` (first-ever Lean 4 universal bound).
2. Exact finite-`n` zero-error-term Two-Endpoint Shell Inequality.
3. Explicit `Ω(log n / M^2)` lower bound for bounded-endpoint-density Sidon sets at arbitrary diameter `D`.
4. Explicit `Ω(log log n)` lower bound beyond `L^∞` under `√(log(1/r))` endpoint density growth. -/
theorem erdos_153_all_headline :
    (∀ᶠ n in Filter.atTop, (25 : ℝ) ≤ f n) ∧
    (∀ (A : Finset ℕ) (hne : A.Nonempty) (K : ℕ) (x : ℕ → ℝ),
      x 0 = 0 → (∀ k < K, x k ≤ x (k + 1)) → x K ≤ ((A.max' hne - A.min' hne : ℕ) : ℝ) →
      ∑ k ∈ Finset.range K,
        ((x (k + 1) - x k) ^ 2 / (((leftCount A hne (x (k + 1)) * (leftCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1) +
         (x (k + 1) - x k) ^ 2 / (((rightCount A hne (x (k + 1)) * (rightCount A hne (x (k + 1)) + 1) / 2 : ℕ) : ℝ) + 1))
        ≤ gapSqSum (A + A)) ∧
    (∀ (A : Finset ℕ) (hne : A.Nonempty) (K : ℕ), 1 ≤ K → 2 ^ (K - 1) ≤ A.card →
      ∀ (M : ℝ), 0 ≤ M →
      ((∀ j < K, rhoL A hne j ≤ M) ∨ (∀ j < K, rhoR A hne j ≤ M)) →
      (((A.max' hne - A.min' hne : ℕ) : ℝ) ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2)) *
        ((K : ℝ) / (M ^ 2 + 2)) ≤ Q A) ∧
    (∀ (A : Finset ℕ) (hne : A.Nonempty) (K : ℕ), 1 ≤ K → 2 ^ (K - 1) ≤ A.card →
      ∀ (M : ℝ), 0 ≤ M →
      ((∀ j < K, rhoL A hne j ^ 2 ≤ M ^ 2 * ((j : ℝ) + 1)) ∨
       (∀ j < K, rhoR A hne j ^ 2 ≤ M ^ 2 * ((j : ℝ) + 1))) →
      (((A.max' hne - A.min' hne : ℕ) : ℝ) ^ 2 / (4 * ((A + A).card : ℝ) * (A.card : ℝ) ^ 2)) *
        (1 / (M ^ 2 + 2)) * ∑ j ∈ Finset.range K, (1 / ((j : ℝ) + 1)) ≤ Q A) :=
  ⟨erdos_153_universal_ge_25,
   fun _ hne _ x hx0 hxm hxK => two_endpoint_shell_bound hne x hx0 hxm hxK,
   fun _ hne _ hK h2K _ hM hb => bounded_endpoint_density_log_lower hne hK h2K hM hb,
   fun _ hne _ hK h2K _ hM hb => sqrt_log_endpoint_density_lower hne hK h2K hM hb⟩

end Erdos153Quantitative


/-! ## Section 6: Bridge to the verbatim upstream statement `FormalConjectures/ErdosProblems/153.lean` -/

namespace Erdos153Upstream

/-- Verbatim copy of `FormalConjecturesForMathlib.Combinatorics.Basic.IsSidon`
(`variable {α : Type*} [AddCommMonoid α]` instantiated at `ℕ`), commit `9097e2f9` of
`google-deepmind/formal-conjectures`. -/
def IsSidon (A : Set ℕ) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- Define $f(n)$ to be the minimum of
$\frac{1}{t}\sum_{1\leq i<t}(s_{i+1}-s_i)^2$ as $A$ ranges over all Sidon sets of size $n$, where
$A+A=\{s_1<\cdots<s_t\}$.

Verbatim copy of `Erdos153.f` from `FormalConjectures/ErdosProblems/153.lean` (commit
`9097e2f9`), only the namespace changed. Note that the type ascription `: ℝ` makes the
subtraction a *real* subtraction of the sorted values. -/
noncomputable def f (n : ℕ) : ℝ := ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)},
  let s := (A.1 + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 ((A.1 + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A.1 + A).card : ℝ)

end Erdos153Upstream

namespace Erdos153Quantitative

theorem isSidon_eq_upstream (A : Set ℕ) : Erdos153Upstream.IsSidon A ↔ IsSidon A := Iff.rfl

/-- The upstream body of `Erdos153.f` (real subtraction of sorted values) equals our `Q`
(natural subtraction, then cast): the two coincide because the sorted enumeration is strictly
increasing and the index runs over `i ≥ 1`. -/
lemma Q_eq_upstream_body (A : Finset ℕ) :
    Q A = (let s := (A + A).orderIsoOfFin rfl
      (∑ i : Set.Ico 1 ((A + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A + A).card : ℝ)) := by
  unfold Q
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := i.2.1
  have h2 := i.2.2
  have hlt : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2⟩ : Fin (A + A).card) ≤ ⟨i.1, h2⟩ :=
    Fin.mk_le_mk.mpr (Nat.sub_le _ _)
  have hmono := ((A + A).orderIsoOfFin rfl).monotone hlt
  have hle : ((A + A).orderIsoOfFin rfl ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2⟩ : ℕ) ≤
      ((A + A).orderIsoOfFin rfl ⟨i.1, h2⟩ : ℕ) := mod_cast hmono
  rw [Nat.cast_sub hle]

/-- The infimum `f` of this file equals the verbatim upstream `Erdos153.f`. -/
theorem f_eq_upstream : Erdos153Upstream.f = f := by
  unfold Erdos153Upstream.f f
  funext n
  apply iInf_congr
  intro A
  exact (Q_eq_upstream_body A.1).symm

/-- **Headline (upstream constant):** eventually for all `n`, `25 ≤ Erdos153.f n`. -/
theorem erdos_153_upstream_universal_ge_25 : ∀ᶠ n in Filter.atTop, (25 : ℝ) ≤ Erdos153Upstream.f n := by
  rw [f_eq_upstream]
  exact erdos_153_universal_ge_25

end Erdos153Quantitative
