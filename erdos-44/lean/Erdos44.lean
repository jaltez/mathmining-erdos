/-
Erdős Problem #44 (partial, folklore baseline): separated-block + Bose–Chowla extension.

The main theorem `Erdos44Quantitative.erdos_44_one_div_sqrt_two` proves, for every
`N ≥ 1`, every Sidon `A ⊆ {1, ..., N}` and every `ε > 0`, the existence of `M > N`
and `B ⊆ {N+1, ..., M}` with `A ∪ B` Sidon and `(1/√2 − ε)√M ≤ |A ∪ B|`.

Ingredients:
  * Bose–Chowla: for each prime p, a Sidon set of size p inside [0, p²−2]
    (via the cyclic multiplicative group of GF(p²)).
  * Separated-block extension: translate the block far to the right and delete
    every element participating in a forbidden difference (in D(A)) or sum
    (in Σ(A)) with another block element; at most 4|A|² elements are deleted.
  * Bertrand's postulate supplies arbitrarily large primes p.

No `sorry`, no `native_decide`; the Lean kernel verifies the proof.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import FormalConjecturesForMathlib.Combinatorics.Basic

open scoped Pointwise Classical
open Finset

namespace Erdos44Quantitative

noncomputable section

/-- The field `K p = GF(p²)`. -/
abbrev K (p : ℕ) [Fact p.Prime] : Type := GaloisField p 2

lemma card_K (p : ℕ) [Fact p.Prime] : Nat.card (K p) = p ^ 2 :=
  GaloisField.card p 2 (by norm_num)

lemma card_units_K (p : ℕ) [Fact p.Prime] : Nat.card (K p)ˣ = p ^ 2 - 1 := by
  rw [Nat.card_units, card_K]

lemma p_two_le (p : ℕ) [Fact p.Prime] : (2 : ℕ) ≤ p :=
  (Fact.out (p := Nat.Prime p)).two_le

lemma one_lt_n (p : ℕ) [Fact p.Prime] : 1 < p ^ 2 - 1 := by
  have h : 4 ≤ p ^ 2 := by nlinarith [p_two_le p]
  omega

lemma emb_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap (ZMod p) (K p)) := RingHom.injective _

/-- A generator of `K p`'s unit group lies outside the embedded copy of `ZMod p`. -/
lemma gen_not_mem_range (p : ℕ) [Fact p.Prime] (g : (K p)ˣ) (hg : orderOf g = p ^ 2 - 1) :
    (g : K p) ∉ Set.range (algebraMap (ZMod p) (K p)) := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hy
    exact (Units.ne_zero g) hy.symm
  have hpow : (g : K p) ^ (p - 1) = 1 := by
    rw [← hy, ← map_pow, ZMod.pow_card_sub_one_eq_one hy0, map_one]
  have hpow' : g ^ (p - 1) = 1 := Units.ext hpow
  have hdvd : orderOf g ∣ (p - 1) := orderOf_dvd_iff_pow_eq_one.mpr hpow'
  rw [hg] at hdvd
  have hp1 : 0 < p - 1 := by have := p_two_le p; omega
  have hle : p ^ 2 - 1 ≤ p - 1 := Nat.le_of_dvd hp1 hdvd
  have h2 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p := by have := p_two_le p; omega
    zify [h1, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [h2] at hle
  have hle' : (p - 1) * (p + 1) ≤ (p - 1) * 1 := by simpa using hle
  have : p + 1 ≤ 1 := Nat.le_of_mul_le_mul_left hle' hp1
  omega

lemma orderOf_g (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) : orderOf g = p ^ 2 - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hgen, card_units_K]

/-- The unit `θ + x` (`θ = g`), for `x ∈ ZMod p`. -/
def phi (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) (x : ZMod p) : (K p)ˣ :=
  Units.mk0 ((g : K p) + algebraMap (ZMod p) (K p) x) (by
    intro h
    have hneg : (g : K p) = algebraMap (ZMod p) (K p) (-x) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h
    exact gen_not_mem_range p g (orderOf_g p g hgen) ⟨-x, hneg.symm⟩)

lemma phi_coe (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) (x : ZMod p) :
    ((phi p g hgen x : (K p)ˣ) : K p) = (g : K p) + algebraMap (ZMod p) (K p) x := rfl

lemma phi_injective (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    Function.Injective (phi p g hgen) := by
  intro x y h
  have h' : (g : K p) + algebraMap (ZMod p) (K p) x =
      (g : K p) + algebraMap (ZMod p) (K p) y := by
    rw [← phi_coe p g hgen x, ← phi_coe p g hgen y, h]
  exact emb_injective p (by simpa using add_left_cancel h')

lemma pow_g_inj (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) {a b : ℕ}
    (ha : a < p ^ 2 - 1) (hb : b < p ^ 2 - 1) (h : g ^ a = g ^ b) : a = b := by
  have hmod : a ≡ b [MOD (p ^ 2 - 1)] := by
    rw [← orderOf_g p g hgen]
    exact (pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hmod ha hb

lemma exists_exp (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) (x : ZMod p) :
    ∃ a : ℕ, a < p ^ 2 - 1 ∧ g ^ a = phi p g hgen x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen (phi p g hgen x))
  have hnpos : 0 < p ^ 2 - 1 := lt_trans Nat.zero_lt_one (one_lt_n p)
  have hnZ : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by exact_mod_cast hnpos
  have h0 : (0 : ℤ) ≤ k % ((p ^ 2 - 1 : ℕ) : ℤ) := Int.emod_nonneg _ hnZ.ne'
  have hlt : k % ((p ^ 2 - 1 : ℕ) : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hnZ
  refine ⟨(k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, (Int.toNat_lt h0).mpr hlt, ?_⟩
  have key : g ^ (k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat = g ^ k := by
    rw [← zpow_natCast]
    have hcast : (((k % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = k % ((p ^ 2 - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg h0
    rw [hcast]
    have hord : (orderOf g : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by rw [orderOf_g p g hgen]
    rw [← hord]
    exact zpow_mod_orderOf g k
  rw [key, hk]

/-- Discrete log of `θ + x` (in `[0, p²−2]`). -/
def e (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) (x : ZMod p) : Fin (p ^ 2 - 1) :=
  ⟨Classical.choose (exists_exp p g hgen x),
   (Classical.choose_spec (exists_exp p g hgen x)).1⟩

lemma g_pow_e (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) (x : ZMod p) :
    g ^ (e p g hgen x : ℕ) = phi p g hgen x :=
  (Classical.choose_spec (exists_exp p g hgen x)).2

lemma e_injective (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    Function.Injective (e p g hgen) := by
  intro x y h
  have h' : g ^ (e p g hgen x : ℕ) = g ^ (e p g hgen y : ℕ) := by
    rw [congrArg (fun a : Fin (p ^ 2 - 1) => (a : ℕ)) h]
  have h1 : phi p g hgen x = phi p g hgen y := by
    rw [← g_pow_e p g hgen x, ← g_pow_e p g hgen y, h']
  exact phi_injective p g hgen h1

/-- The Bose–Chowla set (as a Finset of naturals in `[0, p²−2]`). -/
def bcSet (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) : Finset ℕ :=
  Finset.univ.image (fun x : ZMod p => (e p g hgen x : ℕ))

lemma bcSet_lt (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    ∀ a ∈ bcSet p g hgen, a < p ^ 2 - 1 := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨x, -, rfl⟩
  exact (e p g hgen x).isLt

lemma bcSet_card (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    (bcSet p g hgen).card = p := by
  rw [bcSet]
  have hinj : Function.Injective (fun x : ZMod p => (e p g hgen x : ℕ)) := by
    intro x y h
    exact e_injective p g hgen (Fin.ext h)
  rw [Finset.card_image_of_injective _ hinj]
  simp [ZMod.card]

/-- The quadratic identity: equal sum and equal product in a field determine the unordered pair. -/
lemma four_point {p : ℕ} [Fact p.Prime] (x₁ y₁ x₂ y₂ : ZMod p)
    (h1 : x₁ + y₁ = x₂ + y₂) (h2 : x₁ * y₁ = x₂ * y₂) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  have hroot : (x₁ - x₂) * (x₁ - y₂) = 0 := by
    linear_combination -h2 + x₁ * h1
  rcases mul_eq_zero.mp hroot with h | h
  · left
    have hx : x₁ = x₂ := sub_eq_zero.mp h
    exact ⟨hx, by linear_combination h1 - hx⟩
  · right
    have hx : x₁ = y₂ := sub_eq_zero.mp h
    exact ⟨hx, by linear_combination h1 - hx⟩

lemma bcSet_sidon (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    IsSidon ((bcSet p g hgen : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have hi₁' : i₁ ∈ bcSet p g hgen := by rwa [Finset.mem_coe] at hi₁
  have hj₁' : j₁ ∈ bcSet p g hgen := by rwa [Finset.mem_coe] at hj₁
  have hi₂' : i₂ ∈ bcSet p g hgen := by rwa [Finset.mem_coe] at hi₂
  have hj₂' : j₂ ∈ bcSet p g hgen := by rwa [Finset.mem_coe] at hj₂
  obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.mp hi₁'
  obtain ⟨y₁, -, hy₁⟩ := Finset.mem_image.mp hi₂'
  obtain ⟨x₂, -, hx₂⟩ := Finset.mem_image.mp hj₁'
  obtain ⟨y₂, -, hy₂⟩ := Finset.mem_image.mp hj₂'
  have hsum' : (e p g hgen x₁ : ℕ) + (e p g hgen y₁ : ℕ) =
      (e p g hgen x₂ : ℕ) + (e p g hgen y₂ : ℕ) := by
    rw [← hx₁, ← hy₁, ← hx₂, ← hy₂] at hsum; exact hsum
  have hunits : phi p g hgen x₁ * phi p g hgen y₁ = phi p g hgen x₂ * phi p g hgen y₂ := by
    rw [← g_pow_e p g hgen x₁, ← g_pow_e p g hgen y₁, ← g_pow_e p g hgen x₂,
      ← g_pow_e p g hgen y₂, ← pow_add, ← pow_add, hsum']
  have hK : ((g : K p) + algebraMap (ZMod p) (K p) x₁) *
        ((g : K p) + algebraMap (ZMod p) (K p) y₁)
      = ((g : K p) + algebraMap (ZMod p) (K p) x₂) *
        ((g : K p) + algebraMap (ZMod p) (K p) y₂) := by
    have := congrArg (fun u : (K p)ˣ => (u : K p)) hunits
    simpa [phi_coe] using this
  have hlin : (g : K p) * algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂)
      = algebraMap (ZMod p) (K p) (x₂ * y₂ - x₁ * y₁) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination hK
  have hzero : x₁ + y₁ - x₂ - y₂ = 0 := by
    by_contra hs
    have hs0 : algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂) ≠ 0 := by
      intro h
      apply hs
      exact emb_injective p (by simpa using h)
    have hg_eq : (g : K p) = algebraMap (ZMod p) (K p) ((x₂ * y₂ - x₁ * y₁) *
        (x₁ + y₁ - x₂ - y₂)⁻¹) := by
      rw [map_mul, map_inv₀]
      refine mul_right_cancel₀ (b := algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂)) hs0 ?_
      rw [hlin, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    exact gen_not_mem_range p g (orderOf_g p g hgen) ⟨_, hg_eq.symm⟩
  have hzero2 : x₂ * y₂ - x₁ * y₁ = 0 := by
    have hs : algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂) = 0 := by rw [hzero, map_zero]
    have hr : algebraMap (ZMod p) (K p) (x₂ * y₂ - x₁ * y₁) = 0 := by
      rw [← hlin, hs, mul_zero]
    exact emb_injective p (by simpa using hr)
  have h1 : x₁ + y₁ = x₂ + y₂ := by linear_combination hzero
  have h2 : x₁ * y₁ = x₂ * y₂ := by linear_combination -hzero2
  rcases four_point x₁ y₁ x₂ y₂ h1 h2 with ⟨hxx, hyy⟩ | ⟨hxy, hyx⟩
  · left
    constructor
    · rw [← hx₁, ← hx₂, hxx]
    · rw [← hy₁, ← hy₂, hyy]
  · right
    constructor
    · rw [← hx₁, ← hy₂, hxy]
    · rw [← hy₁, ← hx₂, hyx]

/-- **Bose–Chowla in Lean**: for every prime `p` there is a Sidon set of `p` integers in
`[0, p²−2]`. -/
theorem exists_sidon_finset (p : ℕ) [Fact p.Prime] :
    ∃ S : Finset ℕ, S.card = p ∧ (∀ a ∈ S, a < p ^ 2 - 1) ∧ IsSidon (S : Set ℕ) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (K p)ˣ)
  exact ⟨bcSet p g hg, bcSet_card p g hg, bcSet_lt p g hg, bcSet_sidon p g hg⟩

end

section Separated

/-- Positive differences of a finite set. -/
def diffFinset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun q => q.1 < q.2)).image (fun q => q.2 - q.1)

/-- Pair sums of a finite set, including doubles. -/
def sumFinset (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image (fun q => q.1 + q.2)

lemma card_diffFinset_le (A : Finset ℕ) : (diffFinset A).card ≤ A.card ^ 2 := by
  calc (diffFinset A).card ≤ ((A ×ˢ A).filter (fun q => q.1 < q.2)).card :=
        Finset.card_image_le
    _ ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

lemma card_sumFinset_le (A : Finset ℕ) : (sumFinset A).card ≤ A.card ^ 2 := by
  calc (sumFinset A).card ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

lemma mem_diffFinset {A : Finset ℕ} {d : ℕ} :
    d ∈ diffFinset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = d := by
  simp only [diffFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩

lemma mem_sumFinset {A : Finset ℕ} {s : ℕ} :
    s ∈ sumFinset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = s := by
  simp only [sumFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- Positive difference of two naturals. -/
def ndiff (x y : ℕ) : ℕ := if x ≤ y then y - x else x - y

lemma ndiff_eq_sub {x y : ℕ} (h : x ≤ y) : ndiff x y = y - x := by
  unfold ndiff; rw [if_pos h]

lemma ndiff_eq_sub' {x y : ℕ} (h : y ≤ x) : ndiff x y = x - y := by
  unfold ndiff
  by_cases hle : x ≤ y
  · have : x = y := le_antisymm hle h
    subst this; simp
  · rw [if_neg hle]

/-- Translation preserves the Sidon property. -/
lemma sidon_translate {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (c : ℕ) :
    IsSidon ((S.image (fun s => s + c) : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have hi₁' : i₁ ∈ S.image (fun s => s + c) := by rwa [Finset.mem_coe] at hi₁
  have hj₁' : j₁ ∈ S.image (fun s => s + c) := by rwa [Finset.mem_coe] at hj₁
  have hi₂' : i₂ ∈ S.image (fun s => s + c) := by rwa [Finset.mem_coe] at hi₂
  have hj₂' : j₂ ∈ S.image (fun s => s + c) := by rwa [Finset.mem_coe] at hj₂
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hi₁'
  obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hj₁'
  obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hi₂'
  obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hj₂'
  have hsum' : s₁ + s₂ = t₁ + t₂ := by omega
  rcases hS s₁ (by simpa using hs₁) t₁ (by simpa using ht₁) s₂ (by simpa using hs₂)
      t₂ (by simpa using ht₂) hsum' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

lemma isSidon_mono {A C : Finset ℕ} (hAC : A ⊆ C) (hC : IsSidon (C : Set ℕ)) :
    IsSidon (A : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  exact hC i₁ (by simpa using hAC (by simpa using hi₁))
    j₁ (by simpa using hAC (by simpa using hj₁))
    i₂ (by simpa using hAC (by simpa using hi₂))
    j₂ (by simpa using hAC (by simpa using hj₂)) hsum

/-- In a Sidon set, equal positive differences force the same unordered pair. -/
lemma sidon_diff_unique {T : Finset ℕ} (hT : IsSidon (T : Set ℕ)) {a b c d : ℕ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hab : a ≠ b) (hcd : c ≠ d) (heq : ndiff a b = ndiff c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha' : a ∈ (T : Set ℕ) := by simpa using ha
  have hb' : b ∈ (T : Set ℕ) := by simpa using hb
  have hc' : c ∈ (T : Set ℕ) := by simpa using hc
  have hd' : d ∈ (T : Set ℕ) := by simpa using hd
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · have hs : b + c = d + a := by
      rw [ndiff_eq_sub h1.le, ndiff_eq_sub h2.le] at heq; omega
    rcases hT b hb' d hd' c hc' a ha' hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h4.symm, h3⟩
    · omega
  · have hs : b + d = c + a := by
      rw [ndiff_eq_sub h1.le, ndiff_eq_sub' h2.le] at heq; omega
    rcases hT b hb' c hc' d hd' a ha' hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr ⟨h4.symm, h3⟩
    · omega
  · have hs : a + c = d + b := by
      rw [ndiff_eq_sub' h1.le, ndiff_eq_sub h2.le] at heq; omega
    rcases hT a ha' d hd' c hc' b hb' hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4.symm⟩
    · omega
  · have hs : a + d = c + b := by
      rw [ndiff_eq_sub' h1.le, ndiff_eq_sub' h2.le] at heq; omega
    rcases hT a ha' c hc' d hd' b hb' hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4.symm⟩
    · omega

/-- In a Sidon set, equal sums force the same unordered pair. -/
lemma sidon_sum_unique {T : Finset ℕ} (hT : IsSidon (T : Set ℕ)) {a b c d : ℕ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  hT a (by simpa using ha) c (by simpa using hc) b (by simpa using hb) d (by simpa using hd) heq

/-- The separated-block completion of `S` (translated by `t`) avoiding `A`. -/
def goodSet (A S : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (S.image (fun s => s + t)).filter (fun b =>
    (∀ b' ∈ S.image (fun s => s + t), b' ≠ b → ndiff b b' ∉ diffFinset A) ∧
    (∀ b' ∈ S.image (fun s => s + t), b + b' ∉ sumFinset A))

lemma isSidon_union_of_separated {A B B0 : Finset ℕ} {N L t : ℕ}
    (hAs : IsSidon (A : Set ℕ)) (hB0s : IsSidon (B0 : Set ℕ)) (hBsub : B ⊆ B0)
    (hAr : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hBr : ∀ b ∈ B, t ≤ b ∧ b ≤ t + L)
    (hsep1 : 2 * N < t) (hsep2 : N + L < t)
    (hnotD : ∀ b ∈ B, ∀ b' ∈ B0, b' ≠ b → ndiff b b' ∉ diffFinset A)
    (hnotSum : ∀ b ∈ B, ∀ b' ∈ B0, b + b' ∉ sumFinset A) :
    IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have mi1 : i₁ ∈ A ∨ i₁ ∈ B := by
    have h : i₁ ∈ (A ∪ B : Finset ℕ) := by simpa using hi₁
    exact Finset.mem_union.mp h
  have mj1 : j₁ ∈ A ∨ j₁ ∈ B := by
    have h : j₁ ∈ (A ∪ B : Finset ℕ) := by simpa using hj₁
    exact Finset.mem_union.mp h
  have mi2 : i₂ ∈ A ∨ i₂ ∈ B := by
    have h : i₂ ∈ (A ∪ B : Finset ℕ) := by simpa using hi₂
    exact Finset.mem_union.mp h
  have mj2 : j₂ ∈ A ∨ j₂ ∈ B := by
    have h : j₂ ∈ (A ∪ B : Finset ℕ) := by simpa using hj₂
    exact Finset.mem_union.mp h
  have hA_sum : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ ∈ sumFinset A := by
    intro a₁ ha₁ a₂ ha₂; exact (mem_sumFinset).mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  have hA_diff : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ndiff a₁ a₂ ∈ diffFinset A := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [mem_diffFinset]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₁, ha₁, a₂, ha₂, h, (ndiff_eq_sub h.le).symm⟩
    · exact ⟨a₂, ha₂, a₁, ha₁, h, (ndiff_eq_sub' h.le).symm⟩
  have hB0of : ∀ x ∈ B, x ∈ B0 := fun x hx => hBsub hx
  have cross : ∀ (p q : ℕ), p ∈ B → q ∈ B0 → p ≠ q → ∀ (r s : ℕ), r ∈ A → s ∈ A →
      r ≠ s → ndiff p q = ndiff r s → False := by
    intro p q hp hq hpq r s hr hs hrs h
    exact hnotD p hp q hq hpq.symm (h ▸ hA_diff r hr s hs hrs)
  rcases mi1 with h1 | h1 <;> rcases mi2 with h2 | h2 <;>
    rcases mj1 with h3 | h3 <;> rcases mj2 with h4 | h4
  · -- A A A A
    exact hAs i₁ (by simpa using h1) j₁ (by simpa using h3) i₂ (by simpa using h2)
      j₂ (by simpa using h4) hsum
  · -- A A A B : j₂ ∈ B, j₂ ≤ i₁ + i₂ ≤ 2N < t ≤ j₂
    exfalso
    have a1 := (hAr i₁ h1).2; have a2 := (hAr i₂ h2).2; have a3 := (hAr j₁ h3).2
    have b1 := (hBr j₂ h4).1
    omega
  · -- A A B A : j₁ ∈ B
    exfalso
    have a1 := (hAr i₁ h1).2; have a2 := (hAr i₂ h2).2; have a3 := (hAr j₂ h4).2
    have b1 := (hBr j₁ h3).1
    omega
  · -- A A B B : sum Σ(A) hit by j₁ ∈ B, j₂ ∈ B0
    exfalso
    have hmem : j₁ + j₂ ∈ sumFinset A := by
      rw [← hsum]; exact hA_sum i₁ h1 i₂ h2
    exact hnotSum j₁ h3 j₂ (hB0of j₂ h4) hmem
  · -- A B A A : i₂ ∈ B
    exfalso
    have a1 := (hAr i₁ h1).2; have a2 := (hAr j₁ h3).2; have a3 := (hAr j₂ h4).2
    have b1 := (hBr i₂ h2).1
    omega
  · -- A B A B : i₁,j₁ ∈ A; i₂,j₂ ∈ B
    by_cases heq : i₁ = j₁
    · left; exact ⟨heq, by omega⟩
    · exfalso
      have hij : i₂ ≠ j₂ := by intro h; exact heq (by omega)
      have hd : ndiff i₂ j₂ = ndiff i₁ j₁ := by
        unfold ndiff; split_ifs <;> omega
      exact cross i₂ j₂ h2 (hB0of j₂ h4) hij i₁ j₁ h1 h3 heq hd
  · -- A B B A : i₁,j₂ ∈ A; i₂,j₁ ∈ B
    by_cases heq : i₁ = j₂
    · right; exact ⟨heq, by omega⟩
    · exfalso
      have hij : i₂ ≠ j₁ := by intro h; exact heq (by omega)
      have hd : ndiff i₂ j₁ = ndiff i₁ j₂ := by
        unfold ndiff; split_ifs <;> omega
      exact cross i₂ j₁ h2 (hB0of j₁ h3) hij i₁ j₂ h1 h4 heq hd
  · -- A B B B : i₁ ∈ A, i₂,j₁,j₂ ∈ B
    exfalso
    have b1 := (hBr i₂ h2); have b2 := (hBr j₁ h3); have b3 := (hBr j₂ h4)
    have a1 := (hAr i₁ h1)
    omega
  · -- B A A A : i₁ ∈ B
    exfalso
    have a1 := (hAr i₂ h2).2; have a2 := (hAr j₁ h3).2; have a3 := (hAr j₂ h4).2
    have b1 := (hBr i₁ h1).1
    omega
  · -- B A A B : i₁,j₂ ∈ B; i₂,j₁ ∈ A
    by_cases heq : i₁ = j₂
    · right; exact ⟨heq, by omega⟩
    · exfalso
      have hij : i₂ ≠ j₁ := by intro h; exact heq (by omega)
      have hd : ndiff i₁ j₂ = ndiff i₂ j₁ := by
        unfold ndiff; split_ifs <;> omega
      exact cross i₁ j₂ h1 (hB0of j₂ h4) heq i₂ j₁ h2 h3 hij hd
  · -- B A B A : i₁,j₁ ∈ B; i₂,j₂ ∈ A
    by_cases heq : i₁ = j₁
    · left; exact ⟨heq, by omega⟩
    · exfalso
      have hij : i₂ ≠ j₂ := by intro h; exact heq (by omega)
      have hd : ndiff i₁ j₁ = ndiff i₂ j₂ := by
        unfold ndiff; split_ifs <;> omega
      exact cross i₁ j₁ h1 (hB0of j₁ h3) heq i₂ j₂ h2 h4 hij hd
  · -- B A B B : i₂ ∈ A, i₁,j₁,j₂ ∈ B
    exfalso
    have b1 := (hBr i₁ h1); have b2 := (hBr j₁ h3); have b3 := (hBr j₂ h4)
    have a1 := (hAr i₂ h2)
    omega
  · -- B B A A : sum Σ(A) hit by i₁ ∈ B, i₂ ∈ B0
    exfalso
    have hmem : i₁ + i₂ ∈ sumFinset A := by
      rw [hsum]; exact hA_sum j₁ h3 j₂ h4
    exact hnotSum i₁ h1 i₂ (hB0of i₂ h2) hmem
  · -- B B A B : j₁ ∈ A, i₁,i₂,j₂ ∈ B
    exfalso
    have b1 := (hBr i₁ h1); have b2 := (hBr i₂ h2); have b3 := (hBr j₂ h4)
    have a1 := (hAr j₁ h3)
    omega
  · -- B B B A : j₂ ∈ A, i₁,i₂,j₁ ∈ B
    exfalso
    have b1 := (hBr i₁ h1); have b2 := (hBr i₂ h2); have b3 := (hBr j₁ h3)
    have a1 := (hAr j₂ h4)
    omega
  · -- B B B B
    exact hB0s i₁ (by simpa using hB0of i₁ h1) j₁ (by simpa using hB0of j₁ h3)
      i₂ (by simpa using hB0of i₂ h2) j₂ (by simpa using hB0of j₂ h4) hsum

/-- **Separated-block extension.** Given a Sidon `A ⊆ [1,N]` and a Sidon `S ⊆ [0,L]`, there is
a Sidon completion `B ⊆ [N+1, 2L+3N+2]` with `|B| ≥ |S| - 4|A|²`. -/
theorem extend_separated {A S : Finset ℕ} {N L : ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hS : ∀ s ∈ S, s ≤ L)
    (hAs : IsSidon (A : Set ℕ)) (hSs : IsSidon (S : Set ℕ)) :
    ∃ B : Finset ℕ,
      B ⊆ Finset.Icc (N + 1) (2 * L + 3 * N + 2) ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      S.card ≤ B.card + 4 * A.card ^ 2 := by
  classical
  set t : ℕ := L + 3 * N + 2 with ht
  set B0 : Finset ℕ := S.image (fun s => s + t) with hB0
  set D : Finset ℕ := diffFinset A with hD
  set Sig : Finset ℕ := sumFinset A with hSig
  set B : Finset ℕ := B0.filter (fun b =>
    (∀ b' ∈ B0, b' ≠ b → ndiff b b' ∉ D) ∧ (∀ b' ∈ B0, b + b' ∉ Sig)) with hB
  have hB0_mem : ∀ b, b ∈ B0 ↔ ∃ s ∈ S, s + t = b := by
    intro b; rw [hB0, Finset.mem_image]
  have hB0_range : ∀ b ∈ B0, t ≤ b ∧ b ≤ t + L := by
    intro b hb
    obtain ⟨s, hs, rfl⟩ := (hB0_mem b).mp hb
    have := hS s hs
    constructor <;> omega
  have hBsub : B ⊆ B0 := by rw [hB]; exact Finset.filter_subset _ _
  have hB_range : ∀ b ∈ B, t ≤ b ∧ b ≤ t + L := fun b hb => hB0_range b (hBsub hb)
  have hB0_sidon : IsSidon (B0 : Set ℕ) := by
    rw [hB0]; exact sidon_translate hSs t
  have hnotD' : ∀ b ∈ B, ∀ b' ∈ B0, b' ≠ b → ndiff b b' ∉ diffFinset A := by
    intro b hb b' hb' hne hd
    have := (Finset.mem_filter.mp hb).2.1 b' hb' hne
    exact this (by rw [hD]; exact hd)
  have hnotSum' : ∀ b ∈ B, ∀ b' ∈ B0, b + b' ∉ sumFinset A := by
    intro b hb b' hb' hs
    have := (Finset.mem_filter.mp hb).2.2 b' hb'
    exact this (by rw [hSig]; exact hs)
  refine ⟨B, ?_, ?_, ?_⟩
  · -- range
    intro b hb
    have hb' := hB_range b hb
    rw [Finset.mem_Icc]
    constructor <;> omega
  · -- Sidon of A ∪ B
    refine isSidon_union_of_separated hAs hB0_sidon hBsub hA hB_range ?_ ?_ hnotD' hnotSum'
    · omega
    · omega
  · -- cardinality
    set Pdiff : Finset (ℕ × ℕ) :=
      (B0 ×ˢ B0).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 ∈ D) with hPdiff
    set Psum : Finset (ℕ × ℕ) :=
      (B0 ×ˢ B0).filter (fun q => q.1 ≤ q.2 ∧ q.1 + q.2 ∈ Sig) with hPsum
    have hPdiff_card : Pdiff.card ≤ D.card := by
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.2 - q.1) (Pdiff : Set (ℕ × ℕ)) := by
        rintro ⟨q1, q2⟩ hq ⟨r1, r2⟩ hr heq
        simp only [hPdiff, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq hr
        obtain ⟨⟨hq1, hq2⟩, hqlt, _⟩ := hq
        obtain ⟨⟨hr1, hr2⟩, hrlt, _⟩ := hr
        dsimp only at heq
        have hne1 : q1 ≠ q2 := by omega
        have hne2 : r1 ≠ r2 := by omega
        have hnd : ndiff q1 q2 = ndiff r1 r2 := by
          rw [ndiff_eq_sub hqlt.le, ndiff_eq_sub hrlt.le]; exact heq
        rcases sidon_diff_unique hB0_sidon hq1 hq2 hr1 hr2 hne1 hne2 hnd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; omega
      calc Pdiff.card = (Pdiff.image (fun q : ℕ × ℕ => q.2 - q.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ D.card := by
            apply Finset.card_le_card
            intro d hd
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
            have hq' := Finset.mem_filter.mp (show q ∈ (B0 ×ˢ B0).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 ∈ D) from by rwa [hPdiff] at hq)
            exact hq'.2.2
    have hPsum_card : Psum.card ≤ Sig.card := by
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 + q.2) (Psum : Set (ℕ × ℕ)) := by
        rintro ⟨q1, q2⟩ hq ⟨r1, r2⟩ hr heq
        simp only [hPsum, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq hr
        obtain ⟨⟨hq1, hq2⟩, hle1, _⟩ := hq
        obtain ⟨⟨hr1, hr2⟩, hle2, _⟩ := hr
        dsimp only at heq
        rcases sidon_sum_unique hB0_sidon hq1 hq2 hr1 hr2 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact Prod.ext (by omega) (by omega)
      calc Psum.card = (Psum.image (fun q : ℕ × ℕ => q.1 + q.2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Sig.card := by
            apply Finset.card_le_card
            intro d hd
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
            have hq' := Finset.mem_filter.mp (show q ∈ (B0 ×ˢ B0).filter (fun q => q.1 ≤ q.2 ∧ q.1 + q.2 ∈ Sig) from by rwa [hPsum] at hq)
            exact hq'.2.2
    have hbad_sub : B0 \ B ⊆
        (Pdiff.image (fun q => q.1)) ∪ (Pdiff.image (fun q => q.2)) ∪
          ((Psum.image (fun q => q.1)) ∪ (Psum.image (fun q => q.2))) := by
      intro b hb
      have hb0 : b ∈ B0 := (Finset.mem_sdiff.mp hb).1
      have hbB : b ∉ B := (Finset.mem_sdiff.mp hb).2
      by_cases h1 : ∃ b' ∈ B0, b' ≠ b ∧ ndiff b b' ∈ D
      · rcases h1 with ⟨b', hb', hne, hd⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp : (b', b) ∈ Pdiff := by
            rw [hPdiff]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', hb0⟩, hlt, ?_⟩
            show b - b' ∈ D
            rw [ndiff_eq_sub' hlt.le] at hd; exact hd
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(b', b), hp, rfl⟩))
        · have hp : (b, b') ∈ Pdiff := by
            rw [hPdiff]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb0, hb'⟩, hgt, ?_⟩
            show b' - b ∈ D
            rw [ndiff_eq_sub hgt.le] at hd; exact hd
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(b, b'), hp, rfl⟩))
      · have hnot1 : ∀ b' ∈ B0, b' ≠ b → ndiff b b' ∉ D := by
          intro b' hb' hne hd; exact h1 ⟨b', hb', hne, hd⟩
        have h2 : ∃ b' ∈ B0, b + b' ∈ Sig := by
          by_contra h
          apply hbB
          rw [hB]
          exact Finset.mem_filter.mpr ⟨hb0, hnot1, fun b' hb' hs => h ⟨b', hb', hs⟩⟩
        rcases h2 with ⟨b', hb', hs⟩
        rcases le_total b b' with hle | hle
        · have hp : (b, b') ∈ Psum := by
            rw [hPsum]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb0, hb'⟩, hle, hs⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(b, b'), hp, rfl⟩))
        · have hp : (b', b) ∈ Psum := by
            rw [hPsum]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb', hb0⟩, hle, ?_⟩
            rw [add_comm]; exact hs
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(b', b), hp, rfl⟩))
    have hbad_card : (B0 \ B).card ≤ 2 * Pdiff.card + 2 * Psum.card := by
      have h1 : (B0 \ B).card ≤
          (Pdiff.image (fun q => q.1)).card + (Pdiff.image (fun q => q.2)).card +
            ((Psum.image (fun q => q.1)).card + (Psum.image (fun q => q.2)).card) := by
        calc (B0 \ B).card
            ≤ ((Pdiff.image (fun q => q.1)) ∪ (Pdiff.image (fun q => q.2)) ∪
                ((Psum.image (fun q => q.1)) ∪ (Psum.image (fun q => q.2)))).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ((Pdiff.image (fun q => q.1)) ∪ (Pdiff.image (fun q => q.2))).card +
                ((Psum.image (fun q => q.1)) ∪ (Psum.image (fun q => q.2))).card :=
              Finset.card_union_le _ _
          _ ≤ ((Pdiff.image (fun q => q.1)).card + (Pdiff.image (fun q => q.2)).card) +
                ((Psum.image (fun q => q.1)).card + (Psum.image (fun q => q.2)).card) :=
              add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      have h2 : (Pdiff.image (fun q => q.1)).card + (Pdiff.image (fun q => q.2)).card +
            ((Psum.image (fun q => q.1)).card + (Psum.image (fun q => q.2)).card)
          ≤ 2 * Pdiff.card + 2 * Psum.card := by
        have a1 := Finset.card_image_le (s := Pdiff) (f := fun q : ℕ × ℕ => q.1)
        have a2 := Finset.card_image_le (s := Pdiff) (f := fun q : ℕ × ℕ => q.2)
        have a3 := Finset.card_image_le (s := Psum) (f := fun q : ℕ × ℕ => q.1)
        have a4 := Finset.card_image_le (s := Psum) (f := fun q : ℕ × ℕ => q.2)
        omega
      omega
    have hS_card : S.card = B0.card := by
      rw [hB0, Finset.card_image_of_injective]
      intro a b h; exact add_right_cancel h
    have hB0_split : B.card + (B0 \ B).card = B0.card := by
      have := Finset.card_sdiff_add_card_eq_card hBsub
      omega
    have hD_le : D.card ≤ A.card ^ 2 := by rw [hD]; exact card_diffFinset_le A
    have hSig_le : Sig.card ≤ A.card ^ 2 := by rw [hSig]; exact card_sumFinset_le A
    have hbad_ub : (B0 \ B).card ≤ 4 * A.card ^ 2 := by
      calc (B0 \ B).card ≤ 2 * Pdiff.card + 2 * Psum.card := hbad_card
        _ ≤ 2 * D.card + 2 * Sig.card := by omega
        _ ≤ 2 * A.card ^ 2 + 2 * A.card ^ 2 := by omega
        _ = 4 * A.card ^ 2 := by ring
    omega

section Final

lemma sqrt_quad_le {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    Real.sqrt (x ^ 2 + c) ≤ x + c / (2 * x) := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have h : (x + c / (2 * x)) ^ 2 = x ^ 2 + c + c ^ 2 / (4 * x ^ 2) := by
      field_simp
      ring
    have h2 : 0 ≤ c ^ 2 / (4 * x ^ 2) := by positivity
    linarith

/-- **Main theorem (Erdős #44, partial): separated-block + Bose–Chowla extension.**
Every finite Sidon set `A ⊆ [1,N]` extends to a Sidon set `A ∪ B ⊆ [1,M]` of size at least
`(1/√2 − ε)√M`. -/
theorem erdos_44_one_div_sqrt_two
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hAs : IsSidon (A : Set ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc (N + 1) M ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ) := by
  -- pick a large prime p
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * (N : ℝ) ^ 2 / ε)
  set n : ℕ := max m 2 + 1 with hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have : Fact p.Prime := ⟨hp⟩
  have hpm : (m : ℝ) < (p : ℝ) := by
    have : m < p := lt_of_le_of_lt (le_max_left m 2) (lt_trans (Nat.lt_succ_self (max m 2)) hnp)
    exact_mod_cast this
  have hpbig : 8 * (N : ℝ) ^ 2 / ε < (p : ℝ) := lt_trans hm hpm
  have hεp : 8 * (N : ℝ) ^ 2 < ε * (p : ℝ) := by
    rw [div_lt_iff₀ hε] at hpbig; linarith
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- Bose–Chowla block
  obtain ⟨S, hScard, hSlt, hSs⟩ := exists_sidon_finset p
  set L : ℕ := p ^ 2 - 2 with hLdef
  have hSle : ∀ s ∈ S, s ≤ L := by
    intro s hs; have := hSlt s hs; omega
  -- separated-block extension
  have hAr : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := by
    intro a ha; exact Finset.mem_Icc.mp (hA ha)
  obtain ⟨B, hBrange, hABs, hBcard⟩ := extend_separated hAr hSle hAs hSs
  set M : ℕ := 2 * L + 3 * N + 2 with hM
  refine ⟨M, ?_, B, ?_, hABs, ?_⟩
  · have hp2' : 9 ≤ p ^ 2 := by nlinarith
    omega
  · exact hBrange
  · -- analytic inequality
    have hAcard : A.card ≤ N := by
      calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
        _ = N := by simp
    have hBcard' : p ≤ B.card + 4 * N ^ 2 := by
      have h1 : A.card ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hAcard 2
      have h2 : 4 * A.card ^ 2 ≤ 4 * N ^ 2 := Nat.mul_le_mul_left 4 h1
      have h3 : S.card ≤ B.card + 4 * N ^ 2 := le_trans hBcard (by omega)
      omega
    have hABcard : p ≤ (A ∪ B).card + 4 * N ^ 2 := by
      have hsub : B ⊆ A ∪ B := Finset.subset_union_right
      have := Finset.card_le_card hsub
      omega
    have hABcardR : (p : ℝ) - 4 * (N : ℝ) ^ 2 ≤ (((A ∪ B).card : ℕ) : ℝ) := by
      have : (p : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ) + 4 * (N : ℝ) ^ 2 := by exact_mod_cast hABcard
      linarith
    have hMle : M ≤ 2 * p ^ 2 + 3 * N := by
      have hL : L = p ^ 2 - 2 := hLdef
      have hp2'' : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hMge : p ^ 2 ≤ M := by
      have hL : L = p ^ 2 - 2 := hLdef
      have hp2'' : 4 ≤ p ^ 2 := by nlinarith
      omega
    have hMgeR : ((p : ℝ)) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hMge
    have hqpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * (p : ℝ) ^ 2 + 3 * (N : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have : (M : ℝ) ≤ 2 * (p : ℝ) ^ 2 + 3 * (N : ℝ) := by exact_mod_cast hMle
      linarith
    have hhalf : (1 / Real.sqrt 2) * Real.sqrt (2 * (p : ℝ) ^ 2 + 3 * (N : ℝ))
        ≤ (p : ℝ) + 3 * (N : ℝ) / (4 * (p : ℝ)) := by
      have h1 : (1 / Real.sqrt 2) * Real.sqrt (2 * (p : ℝ) ^ 2 + 3 * (N : ℝ))
          = Real.sqrt ((2 * (p : ℝ) ^ 2 + 3 * (N : ℝ)) / 2) := by
        have hsq : (1 / Real.sqrt 2) = Real.sqrt (1 / 2) := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]
        rw [hsq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        ring
      rw [h1]
      have hc : (0 : ℝ) ≤ 3 * (N : ℝ) / 2 := by positivity
      have hsq := sqrt_quad_le hqpos hc
      have heq : (2 * (p : ℝ) ^ 2 + 3 * (N : ℝ)) / 2 = (p : ℝ) ^ 2 + 3 * (N : ℝ) / 2 := by ring
      rw [heq]
      refine hsq.trans (le_of_eq ?_)
      field_simp
      ring
    have hsqrt_ge : (p : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq hqpos.le]
      apply Real.sqrt_le_sqrt
      simpa using hMgeR
    have hkey : (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ) ≤ (p : ℝ) - 4 * (N : ℝ) ^ 2 := by
      have hexp : (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ)
          = (1 / Real.sqrt 2) * Real.sqrt (M : ℝ) - ε * Real.sqrt (M : ℝ) := by ring
      rw [hexp]
      have h1 : (1 / Real.sqrt 2) * Real.sqrt (M : ℝ)
          ≤ (p : ℝ) + 3 * (N : ℝ) / (4 * (p : ℝ)) := by
        calc (1 / Real.sqrt 2) * Real.sqrt (M : ℝ)
            ≤ (1 / Real.sqrt 2) * Real.sqrt (2 * (p : ℝ) ^ 2 + 3 * (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ ≤ _ := hhalf
      have h2 : ε * (p : ℝ) ≤ ε * Real.sqrt (M : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsqrt_ge hε.le
      have h3 : 3 * (N : ℝ) / (4 * (p : ℝ)) ≤ 4 * (N : ℝ) ^ 2 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rw [div_le_iff₀ (by positivity)]
        have hA : (3 : ℝ) ≤ 16 * (p : ℝ) := by nlinarith
        have hB : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hC : 3 * (N : ℝ) ≤ (16 * (p : ℝ)) * (N : ℝ) ^ 2 :=
          mul_le_mul hA hB (by positivity) (by positivity)
        nlinarith [hC]
      have h4 : 4 * (N : ℝ) ^ 2 + 4 * (N : ℝ) ^ 2 ≤ ε * (p : ℝ) := by linarith
      linarith
    exact hkey.trans hABcardR

end Final

end Separated

section DensityOneSmall

/-- Modular Sidon property: all unordered pair sums (with repetitions) are distinct
modulo `V`. -/
def ModSidon (V : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i₁ ∈ S, ∀ j₁ ∈ S, ∀ i₂ ∈ S, ∀ j₂ ∈ S,
    (i₁ + i₂) ≡ (j₁ + j₂) [MOD V] →
      (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

lemma modSidon_to_isSidon {V : ℕ} {S : Finset ℕ} (hS : ModSidon V S) :
    IsSidon (S : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  have hi₁' : i₁ ∈ S := by simpa using hi₁
  have hj₁' : j₁ ∈ S := by simpa using hj₁
  have hi₂' : i₂ ∈ S := by simpa using hi₂
  have hj₂' : j₂ ∈ S := by simpa using hj₂
  exact hS i₁ hi₁' j₁ hj₁' i₂ hi₂' j₂ hj₂' (by rw [hsum])

/-- The modular Bose–Chowla four-point power identity. -/
lemma e_sum_pow_eq (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g)
    (x₁ y₁ x₂ y₂ : ZMod p)
    (hpow : g ^ ((e p g hgen x₁ : ℕ) + (e p g hgen y₁ : ℕ)) =
      g ^ ((e p g hgen x₂ : ℕ) + (e p g hgen y₂ : ℕ))) :
    ((e p g hgen x₁ : ℕ) = (e p g hgen x₂ : ℕ) ∧
        (e p g hgen y₁ : ℕ) = (e p g hgen y₂ : ℕ)) ∨
      ((e p g hgen x₁ : ℕ) = (e p g hgen y₂ : ℕ) ∧
        (e p g hgen y₁ : ℕ) = (e p g hgen x₂ : ℕ)) := by
  have hunits : phi p g hgen x₁ * phi p g hgen y₁ =
      phi p g hgen x₂ * phi p g hgen y₂ := by
    rw [← g_pow_e p g hgen x₁, ← g_pow_e p g hgen y₁, ← g_pow_e p g hgen x₂,
      ← g_pow_e p g hgen y₂, ← pow_add, ← pow_add, hpow]
  have hK : ((g : K p) + algebraMap (ZMod p) (K p) x₁) *
        ((g : K p) + algebraMap (ZMod p) (K p) y₁)
      = ((g : K p) + algebraMap (ZMod p) (K p) x₂) *
        ((g : K p) + algebraMap (ZMod p) (K p) y₂) := by
    have := congrArg (fun u : (K p)ˣ => (u : K p)) hunits
    simpa [phi_coe] using this
  have hlin : (g : K p) * algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂)
      = algebraMap (ZMod p) (K p) (x₂ * y₂ - x₁ * y₁) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination hK
  have hzero : x₁ + y₁ - x₂ - y₂ = 0 := by
    by_contra hs
    have hs0 : algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂) ≠ 0 := by
      intro h
      apply hs
      exact emb_injective p (by simpa using h)
    have hg_eq : (g : K p) = algebraMap (ZMod p) (K p) ((x₂ * y₂ - x₁ * y₁) *
        (x₁ + y₁ - x₂ - y₂)⁻¹) := by
      rw [map_mul, map_inv₀]
      refine mul_right_cancel₀ (b := algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂)) hs0 ?_
      rw [hlin, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    exact gen_not_mem_range p g (orderOf_g p g hgen) ⟨_, hg_eq.symm⟩
  have hzero2 : x₂ * y₂ - x₁ * y₁ = 0 := by
    have hs : algebraMap (ZMod p) (K p) (x₁ + y₁ - x₂ - y₂) = 0 := by rw [hzero, map_zero]
    have hr : algebraMap (ZMod p) (K p) (x₂ * y₂ - x₁ * y₁) = 0 := by
      rw [← hlin, hs, mul_zero]
    exact emb_injective p (by simpa using hr)
  have h1 : x₁ + y₁ = x₂ + y₂ := by linear_combination hzero
  have h2 : x₁ * y₁ = x₂ * y₂ := by linear_combination -hzero2
  rcases four_point x₁ y₁ x₂ y₂ h1 h2 with ⟨hxx, hyy⟩ | ⟨hxy, hyx⟩
  · left
    constructor
    · exact congrArg Fin.val (congrArg (e p g hgen) hxx)
    · exact congrArg Fin.val (congrArg (e p g hgen) hyy)
  · right
    constructor
    · exact congrArg Fin.val (congrArg (e p g hgen) hxy)
    · exact congrArg Fin.val (congrArg (e p g hgen) hyx)

lemma bcSet_modSidon (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) :
    ModSidon (p ^ 2 - 1) (bcSet p g hgen) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hmod
  obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.mp hi₁
  obtain ⟨y₁, -, hy₁⟩ := Finset.mem_image.mp hi₂
  obtain ⟨x₂, -, hx₂⟩ := Finset.mem_image.mp hj₁
  obtain ⟨y₂, -, hy₂⟩ := Finset.mem_image.mp hj₂
  have hZ : (((i₁ + i₂ : ℕ) : ZMod (p ^ 2 - 1)) =
      ((j₁ + j₂ : ℕ) : ZMod (p ^ 2 - 1))) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hmod
  have hmod' : (i₁ + i₂) ≡ (j₁ + j₂) [MOD orderOf g] := by
    rw [orderOf_g p g hgen]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
  have hpow : g ^ (i₁ + i₂) = g ^ (j₁ + j₂) := (pow_eq_pow_iff_modEq).mpr hmod'
  have hpow' : g ^ ((e p g hgen x₁ : ℕ) + (e p g hgen y₁ : ℕ)) =
      g ^ ((e p g hgen x₂ : ℕ) + (e p g hgen y₂ : ℕ)) := by
    rw [hx₁, hy₁, hx₂, hy₂]
    exact hpow
  rcases e_sum_pow_eq p g hgen x₁ y₁ x₂ y₂ hpow' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by rw [← hx₁, ← hx₂, h1], by rw [← hy₁, ← hy₂, h2]⟩
  · right
    exact ⟨by rw [← hx₁, ← hy₂, h1], by rw [← hy₁, ← hx₂, h2]⟩

lemma mod_cancel_shift {V t a₁ a₂ b₁ b₂ : ℕ}
    (h : (((a₁ + t) % V + (a₂ + t) % V) % V) =
         (((b₁ + t) % V + (b₂ + t) % V) % V)) :
    (a₁ + a₂) % V = (b₁ + b₂) % V := by
  have casteq : ∀ x : ℕ, (((x + t) % V : ℕ) : ZMod V) = ((x + t : ℕ) : ZMod V) := by
    intro x
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod _ _
  have hZ : (((a₁ + t) % V : ℕ) : ZMod V) + (((a₂ + t) % V : ℕ) : ZMod V) =
      (((b₁ + t) % V : ℕ) : ZMod V) + (((b₂ + t) % V : ℕ) : ZMod V) := by
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ V).mpr h
    push_cast at h'
    exact h'
  rw [casteq, casteq, casteq, casteq] at hZ
  push_cast at hZ
  have hZ2 : ((a₁ + a₂ : ℕ) : ZMod V) = ((b₁ + b₂ : ℕ) : ZMod V) := by
    have : ((a₁ + a₂ : ℕ) : ZMod V) + (2 * (t : ZMod V)) =
        ((b₁ + b₂ : ℕ) : ZMod V) + (2 * (t : ZMod V)) := by
      push_cast
      linear_combination hZ
    exact add_right_cancel this
  exact (ZMod.natCast_eq_natCast_iff' (a₁ + a₂) (b₁ + b₂) V).mp hZ2

lemma modSidon_shift {V t : ℕ} {S : Finset ℕ} (hS : ModSidon V S) :
    ModSidon V (S.image (fun a => (a + t) % V)) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hmod
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hj₂
  have hbase := mod_cancel_shift (V := V) (t := t) (a₁ := a₁) (a₂ := a₂)
    (b₁ := b₁) (b₂ := b₂) hmod
  rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hbase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by rw [h1], by rw [h2]⟩
  · right
    exact ⟨by rw [h1], by rw [h2]⟩

lemma shiftMod_inj {V t a b : ℕ} (ha : a < V) (hb : b < V)
    (h : (a + t) % V = (b + t) % V) : a = b := by
  have h1 : (((a + t) % V : ℕ) : ZMod V) = ((a + t : ℕ) : ZMod V) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod _ _
  have h2 : (((b + t) % V : ℕ) : ZMod V) = ((b + t : ℕ) : ZMod V) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod _ _
  have hZ : ((a + t : ℕ) : ZMod V) = ((b + t : ℕ) : ZMod V) := by
    rw [← h1, ← h2, h]
  have hZ' : ((a : ZMod V) = (b : ZMod V)) := by
    push_cast at hZ
    exact add_right_cancel hZ
  have hmod := (ZMod.natCast_eq_natCast_iff a b V).mp hZ'
  simp only [Nat.ModEq] at hmod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

lemma card_shiftMod_of_lt {V t : ℕ} {S : Finset ℕ} (hS : ∀ a ∈ S, a < V) :
    (S.image (fun a => (a + t) % V)).card = S.card := by
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact shiftMod_inj (hS a (by simpa using ha)) (hS b (by simpa using hb)) hab

lemma card_filter_le_of_modSidon {V N : ℕ} {S : Finset ℕ} (hS : ModSidon V S) :
    (S.filter (fun x => x ≤ N)).card ≤ 2 * N + 1 := by
  classical
  set D : Finset ℕ := S.filter (fun x => x ≤ N) with hD
  have hDsub : ∀ x ∈ D, x ≤ N := by
    intro x hx
    have hx' : x ∈ S ∧ x ≤ N := by simpa [hD] using hx
    exact hx'.2
  have hDmem : ∀ x ∈ D, x ∈ S := by
    intro x hx
    have hx' : x ∈ S ∧ x ≤ N := by simpa [hD] using hx
    exact hx'.1
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ))) (D.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    simp only [Finset.mem_coe, Finset.mem_offDiag] at hab hcd
    have hsum : a + d = c + b := by
      have : (a : ℤ) - b = (c : ℤ) - d := heq
      omega
    have hmod : (a + d) ≡ (c + b) [MOD V] := by rw [hsum]
    rcases hS a (hDmem a hab.1) c (hDmem c hcd.1) d (hDmem d hcd.2.1)
        b (hDmem b hab.2.1) hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2.symm
    · exact absurd h1 hab.2.2
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ)))
      (D.offDiag : Set (ℕ × ℕ)) ((Finset.Icc (-(N : ℤ)) N : Finset ℤ) : Set ℤ) := by
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_Icc] at hab ⊢
    have haN := hDsub a hab.1
    have hbN := hDsub b hab.2.1
    omega
  have hcard := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ)))
    hmaps hinj
  have hIcc : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hIcc] at hcard
  have hoff : D.offDiag.card = D.card * D.card - D.card := Finset.offDiag_card D
  rw [hoff] at hcard
  by_contra hle
  have hge : 2 * N + 2 ≤ D.card := by omega
  have hge1 : 2 * N + 1 ≤ D.card - 1 := by omega
  have hmul : (2 * N + 2) * (2 * N + 1) ≤ D.card * (D.card - 1) :=
    Nat.mul_le_mul hge hge1
  have hsub : D.card * D.card - D.card = D.card * (D.card - 1) := by
    have hk : 1 ≤ D.card := by omega
    rw [Nat.mul_sub_left_distrib]
    ring_nf
    -- maybe avoid ring_nf; alternative omega?
  have hbig : (2 * N + 2) * (2 * N + 1) ≤ 2 * N + 1 := by
    have : D.card * (D.card - 1) = D.card * D.card - D.card := hsub.symm
    omega
  nlinarith


lemma pow_not_mem_range_of_not_dvd (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) {d : ℕ}
    (hd : ¬ (p + 1) ∣ d) :
    (g : K p) ^ d ∉ Set.range (algebraMap (ZMod p) (K p)) := by
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hy
    have hne : (g : K p) ^ d ≠ 0 := pow_ne_zero d (Units.ne_zero g)
    exact hne hy.symm
  have hpowK : (((g : K p) ^ d) ^ (p - 1)) = 1 := by
    rw [← hy, ← map_pow, ZMod.pow_card_sub_one_eq_one hy0, map_one]
  have hpowU : g ^ (d * (p - 1)) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    rw [pow_mul]
    exact hpowK
  have hdvd : orderOf g ∣ d * (p - 1) := orderOf_dvd_iff_pow_eq_one.mpr hpowU
  rw [orderOf_g p g hgen] at hdvd
  have hp1 : 0 < p - 1 := by have := p_two_le p; omega
  have hfact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p := by have := p_two_le p; omega
    zify [h1, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [hfact] at hdvd
  rw [mul_comm d (p - 1)] at hdvd
  exact hd (Nat.dvd_of_mul_dvd_mul_left hp1 hdvd)

/-- Every residue `d` with `0 < d < p+1` is a difference of two Bose–Chowla exponents
modulo `p²−1`. -/
lemma bcSet_diff_cover (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) {d : ℕ}
    (hdpos : 0 < d) (hdlt : d < p + 1) :
    ∃ x y : ZMod p,
      (e p g hgen x : ℕ) ≡ d + (e p g hgen y : ℕ) [MOD p ^ 2 - 1] := by
  classical
  letI : Fintype (K p) := Fintype.ofFinite (K p)
  have hdndvd : ¬ (p + 1) ∣ d := by
    intro h; have := Nat.le_of_dvd hdpos h; omega
  have hz_not : (g : K p) ^ d ∉ Set.range (algebraMap (ZMod p) (K p)) :=
    pow_not_mem_range_of_not_dvd p g hgen hdndvd
  let z : K p := (g : K p) ^ d
  let L : ZMod p × ZMod p → K p := fun q =>
    algebraMap (ZMod p) (K p) q.1 - z * algebraMap (ZMod p) (K p) q.2
  have hLinj : Function.Injective L := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' : algebraMap (ZMod p) (K p) x - z * algebraMap (ZMod p) (K p) y =
        algebraMap (ZMod p) (K p) x' - z * algebraMap (ZMod p) (K p) y' := h
    have hdiff : algebraMap (ZMod p) (K p) (x - x') =
        z * algebraMap (ZMod p) (K p) (y - y') := by
      rw [map_sub, map_sub]
      linear_combination h'
    have hyeq : y = y' := by
      by_contra hne
      have hsub : algebraMap (ZMod p) (K p) (y - y') ≠ 0 := by
        intro hzero
        have : y - y' = 0 := emb_injective p (by simpa using hzero)
        exact hne (sub_eq_zero.mp this)
      have hz_eq : z = algebraMap (ZMod p) (K p) ((x - x') * (y - y')⁻¹) := by
        rw [map_mul, map_inv₀]
        refine mul_right_cancel₀ (b := algebraMap (ZMod p) (K p) (y - y')) hsub ?_
        rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
        exact hdiff.symm
      dsimp [z] at hz_eq
      exact hz_not ⟨_, hz_eq.symm⟩
    have hsub0 : algebraMap (ZMod p) (K p) (y - y') = 0 := by
      rw [hyeq, sub_self, map_zero]
    have hxsub : algebraMap (ZMod p) (K p) (x - x') = 0 := by
      rw [hdiff, hsub0, mul_zero]
    have hxeq : x = x' := sub_eq_zero.mp (emb_injective p (by simpa using hxsub))
    exact Prod.ext hxeq hyeq
  have hcard : Fintype.card (ZMod p × ZMod p) = Fintype.card (K p) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_eq_nat_card, card_K]
    ring
  have hLsurj : Function.Surjective L := by
    have hbij := (Fintype.bijective_iff_injective_and_card L).mpr ⟨hLinj, hcard⟩
    exact hbij.2
  let w : K p := (g : K p) * ((g : K p) ^ d - 1)
  obtain ⟨⟨x, y⟩, hxy⟩ := hLsurj w
  have hxy' : algebraMap (ZMod p) (K p) x - (g : K p) ^ d * algebraMap (ZMod p) (K p) y =
      (g : K p) * ((g : K p) ^ d - 1) := hxy
  have hx_eq : algebraMap (ZMod p) (K p) x =
      (g : K p) ^ d * algebraMap (ZMod p) (K p) y +
        (g : K p) * ((g : K p) ^ d - 1) := by
    linear_combination hxy'
  have hgoalK : (g : K p) + algebraMap (ZMod p) (K p) x =
      (g : K p) ^ d * ((g : K p) + algebraMap (ZMod p) (K p) y) := by
    rw [hx_eq]
    ring
  have hphi : phi p g hgen x = g ^ d * phi p g hgen y := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, phi_coe]
    exact hgoalK
  have hpow : (g : (K p)ˣ) ^ (e p g hgen x : ℕ) = g ^ (d + (e p g hgen y : ℕ)) := by
    rw [g_pow_e p g hgen x, hphi, pow_add, g_pow_e p g hgen y]
  have hmod' : (e p g hgen x : ℕ) ≡ (d + (e p g hgen y : ℕ)) [MOD orderOf g] :=
    (pow_eq_pow_iff_modEq).mp hpow
  have hmod : (e p g hgen x : ℕ) ≡ (d + (e p g hgen y : ℕ)) [MOD p ^ 2 - 1] := by
    rwa [orderOf_g p g hgen] at hmod'
  exact ⟨x, y, hmod⟩

lemma shift_contains_pair (p : ℕ) [Fact p.Prime] (g : (K p)ˣ)
    (hgen : ∀ u : (K p)ˣ, u ∈ Subgroup.zpowers g) {N a₁ a₂ : ℕ}
    (ha₁ : a₁ ≤ N) (ha₂ : a₂ ≤ N) (hlt : a₁ < a₂) (hpN : 2 * N + 2 < p) :
    ∃ t : ℕ, a₁ ∈ (bcSet p g hgen).image (fun b => (b + t) % (p ^ 2 - 1)) ∧
      a₂ ∈ (bcSet p g hgen).image (fun b => (b + t) % (p ^ 2 - 1)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
  have hp3 : 3 ≤ p := by omega
  have hN1 : 1 ≤ N := by omega
  have hVdef : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have h1 : 1 ≤ p := by omega
    zify [h1, show 1 ≤ p ^ 2 by nlinarith]
    ring
  have hNV : N < p ^ 2 - 1 := by
    have hpN' : N + 2 < p := by omega
    have hsq : p ≤ p ^ 2 := by nlinarith
    omega
  set V : ℕ := p ^ 2 - 1 with hV
  set d : ℕ := a₂ - a₁ with hd
  have hdpos : 0 < d := by omega
  have hdlt : d < p + 1 := by omega
  obtain ⟨x, y, hmod⟩ := bcSet_diff_cover p g hgen hdpos hdlt
  set s : ℕ := (e p g hgen y : ℕ) with hs
  have hslt : s < V := by
    rw [hs, hV]
    exact (e p g hgen y).isLt
  set t : ℕ := a₁ + V - s with ht
  have hst : s + t = a₁ + V := by rw [ht]; omega
  have ha1ltV : a₁ < V := by omega
  have ha2ltV : a₂ < V := by omega
  have hey_mem : (e p g hgen y : ℕ) ∈ bcSet p g hgen := by
    rw [bcSet]
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hex_mem : (e p g hgen x : ℕ) ∈ bcSet p g hgen := by
    rw [bcSet]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hres1 : (s + t) % V = a₁ := by
    rw [hst, Nat.add_mod_right, Nat.mod_eq_of_lt ha1ltV]
  have hcong : (e p g hgen x : ℕ) + t ≡ (d + s) + t [MOD V] := by
    simpa [hs, hV] using Nat.ModEq.add_right t hmod
  have hdt : (d + s) + t = a₂ + V := by
    have hst' : s + t = a₁ + V := hst
    have hd' : a₁ + d = a₂ := by omega
    calc
      (d + s) + t = d + (s + t) := by ring
      _ = d + (a₁ + V) := by rw [hst']
      _ = (a₁ + d) + V := by ring
      _ = a₂ + V := by rw [hd']
  rw [hdt] at hcong
  have hres2 : ((e p g hgen x : ℕ) + t) % V = a₂ := by
    have h1 : ((e p g hgen x : ℕ) + t) % V = (a₂ + V) % V := hcong
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha2ltV] at h1
    exact h1
  refine ⟨t, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨s, hey_mem, hres1⟩
  · exact Finset.mem_image.mpr ⟨(e p g hgen x : ℕ), hex_mem, by simpa [hV] using hres2⟩

lemma exists_prime_density_one (N : ℕ) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * N + 2 < p ∧
      ((2 * N + 1 : ℕ) : ℝ) < ε * (p : ℝ) := by
  set C : ℝ := max (((2 * N + 1 : ℕ) : ℝ) / ε) ((2 * N + 2 : ℕ) : ℝ) with hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  set n : ℕ := max m 2 + 1 with hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hm_gt_lin : ((2 * N + 2 : ℕ) : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm
  have hm_gt_eps : ((2 * N + 1 : ℕ) : ℝ) / ε < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hm
  have hpm : (m : ℝ) < (p : ℝ) := by
    have : m < p := lt_of_le_of_lt (le_max_left m 2) (lt_trans (Nat.lt_succ_self (max m 2)) hnp)
    exact_mod_cast this
  have hp_lin : 2 * N + 2 < p := by
    have hR : ((2 * N + 2 : ℕ) : ℝ) < (p : ℝ) := lt_trans hm_gt_lin hpm
    exact_mod_cast hR
  have hp_eps : ((2 * N + 1 : ℕ) : ℝ) < ε * (p : ℝ) := by
    have hR : ((2 * N + 1 : ℕ) : ℝ) / ε < (p : ℝ) := lt_trans hm_gt_eps hpm
    have h' := (div_lt_iff₀ hε).mp hR
    nlinarith [h']
  exact ⟨p, hp, hp_lin, hp_eps⟩

/-- **Density one for Sidon prefixes of size ≤ 2.** For every `N ≥ 1`, every Sidon
`A ⊆ [1,N]` with `|A| ≤ 2` and every `ε > 0`, there are `M > N` and `B ⊆ [N+1,M]`
such that `A ∪ B` is Sidon and `(1−ε)√M ≤ |A ∪ B|`. -/
theorem erdos_44_density_one_of_card_le_two
    {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hAs : IsSidon (A : Set ℕ)) (hAcard : A.card ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc (N + 1) M ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      (1 - ε) * Real.sqrt (M : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ) := by
  classical
  obtain ⟨p, hp, hp_lin, hp_eps⟩ := exists_prime_density_one N hN hε
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (K p)ˣ)
  set V : ℕ := p ^ 2 - 1 with hVdef
  set M : ℕ := p ^ 2 - 2 with hM
  set S0 : Finset ℕ := bcSet p g hg with hS0def
  have hS0card : S0.card = p := by rw [hS0def]; exact bcSet_card p g hg
  have hS0lt : ∀ a ∈ S0, a < V := by
    intro a ha
    rw [hVdef]
    exact bcSet_lt p g hg a (by simpa [hS0def] using ha)
  have hS0mod : ModSidon V S0 := by
    rw [hVdef, hS0def]
    exact bcSet_modSidon p g hg
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp2ge2 : 2 ≤ p ^ 2 := by nlinarith
  have hVpos : 0 < V := by rw [hVdef]; omega
  have hNV : N < V := by
    rw [hVdef]
    have hpN : N + 2 < p := by omega
    have hsq : p ≤ p ^ 2 := by nlinarith
    omega
  have hMgtN : N < M := by
    rw [hM]
    have hpN : N + 2 < p := by omega
    have hsq : p + 2 ≤ p ^ 2 := by nlinarith
    omega
  -- construct a modular translate of the Bose–Chowla set containing A
  obtain ⟨t, hAt⟩ : ∃ t : ℕ, ∀ a ∈ A,
      a ∈ (bcSet p g hg).image (fun b => (b + t) % V) := by
    by_cases h2 : A.card = 2
    · obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have ha1 : a₁ ∈ Finset.Icc 1 N := hA (by simp)
      have ha2 : a₂ ∈ Finset.Icc 1 N := hA (by simp)
      have ha1le : a₁ ≤ N := (Finset.mem_Icc.mp ha1).2
      have ha2le : a₂ ≤ N := (Finset.mem_Icc.mp ha2).2
      have hpN : 2 * N + 2 < p := hp_lin
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨t, h1, h2'⟩ := shift_contains_pair p g hg ha1le ha2le hlt hpN
        refine ⟨t, ?_⟩
        intro a ha
        have ha' : a = a₁ ∨ a = a₂ := by simpa using ha
        rcases ha' with rfl | rfl
        · exact h1
        · exact h2'
      · obtain ⟨t, h1, h2'⟩ := shift_contains_pair p g hg ha2le ha1le hgt hpN
        refine ⟨t, ?_⟩
        intro a ha
        have ha' : a = a₁ ∨ a = a₂ := by simpa using ha
        rcases ha' with rfl | rfl
        · exact h2'
        · exact h1
    · -- |A| ≤ 1
      have hle1 : A.card ≤ 1 := by omega
      let a0 : ℕ := if h : A.Nonempty then h.choose else 1
      have ha0_range : 1 ≤ a0 ∧ a0 ≤ N := by
        by_cases hAne : A.Nonempty
        · have hmem : a0 ∈ A := by
            have h1 : a0 = hAne.choose := by simp [a0, hAne]
            rw [h1]
            exact hAne.choose_spec
          exact Finset.mem_Icc.mp (hA hmem)
        · have h1 : a0 = 1 := by simp [a0, hAne]
          rw [h1]
          exact ⟨le_rfl, hN⟩
      have hA_unique : ∀ x ∈ A, x = a0 := by
        intro x hx
        by_cases hAne : A.Nonempty
        · have hmem : a0 ∈ A := by
            have h1 : a0 = hAne.choose := by simp [a0, hAne]
            rw [h1]
            exact hAne.choose_spec
          exact (Finset.card_le_one.mp hle1) x hx a0 hmem
        · exact absurd ⟨x, hx⟩ hAne
      have ha0ltV : a0 < V := by omega
      have hS0ne : S0.Nonempty := by
        have : 0 < S0.card := by rw [hS0card]; exact hp.pos
        exact Finset.card_pos.mp this
      obtain ⟨s0, hs0⟩ := hS0ne
      set t : ℕ := a0 + V - s0 with ht
      have hs0ltV : s0 < V := hS0lt s0 hs0
      refine ⟨t, ?_⟩
      intro a ha
      have haeq : a = a0 := hA_unique a ha
      rw [haeq]
      refine Finset.mem_image.mpr ⟨s0, hs0, ?_⟩
      have ht' : s0 + t = a0 + V := by rw [ht]; omega
      rw [ht', Nat.add_mod_right, Nat.mod_eq_of_lt ha0ltV]
  set S : Finset ℕ := S0.image (fun a => (a + t) % V) with hS
  have hSmod : ModSidon V S := by
    rw [hS]
    exact modSidon_shift (V := V) (t := t) (S := S0) hS0mod
  have hSlt : ∀ a ∈ S, a < V := by
    intro a ha
    rw [hS] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mod_lt _ hVpos
  have hScard : S.card = p := by
    rw [hS]
    rw [card_shiftMod_of_lt hS0lt, hS0card]
  have hAsubS : A ⊆ S := by
    intro a ha
    rw [hS]
    exact hAt a ha
  set D : Finset ℕ := S.filter (fun x => x ≤ N) with hD
  set B : Finset ℕ := S.filter (fun x => N < x) with hB
  have hDcard : D.card ≤ 2 * N + 1 := by
    rw [hD]
    exact card_filter_le_of_modSidon hSmod
  have hDsubS : D ⊆ S := by rw [hD]; exact Finset.filter_subset _ _
  have hBsubS : B ⊆ S := by rw [hB]; exact Finset.filter_subset _ _
  have hpart : B.card + D.card = p := by
    have hf := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => N < x)
    have hnot : S.filter (fun x => ¬ N < x) = D := by
      rw [hD]
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hxN⟩
        exact ⟨hxS, by omega⟩
      · rintro ⟨hxS, hxN⟩
        exact ⟨hxS, by omega⟩
    rw [← hB, hnot, hScard] at hf
    exact hf
  have hABsubS : A ∪ B ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hAsubS hxA
    · exact hBsubS hxB
  have hSidonS : IsSidon (S : Set ℕ) := modSidon_to_isSidon hSmod
  have hSidonAB : IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) := isSidon_mono hABsubS hSidonS
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hxAle : x ≤ N := (Finset.mem_Icc.mp (hA hxA)).2
    have hxB' : x ∈ S.filter (fun x => N < x) := by simpa [hB] using hxB
    have hxBgt : N < x := (Finset.mem_filter.mp hxB').2
    omega
  have hBcard_ge : p - (2 * N + 1) ≤ B.card := by omega
  have hunion_ge : p - (2 * N + 1) ≤ (A ∪ B).card := by
    have hc : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    omega
  have hBrange : B ⊆ Finset.Icc (N + 1) M := by
    intro b hb
    have hbS : b ∈ S := hBsubS hb
    have hb' : b ∈ S.filter (fun x => N < x) := by simpa [hB] using hb
    have hbgt : N < b := (Finset.mem_filter.mp hb').2
    have hblt : b < V := hSlt b hbS
    rw [Finset.mem_Icc]
    constructor
    · omega
    · rw [hM]
      rw [hVdef] at hblt
      omega
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ (p : ℝ) := by
    have hMle : (M : ℝ) ≤ (p : ℝ) ^ 2 := by
      rw [hM]
      rw [Nat.cast_sub hp2ge2]
      push_cast
      nlinarith
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [hMle]
  have hKnonneg : (0 : ℝ) ≤ (p : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by
    have hle : (2 * N + 1 : ℕ) ≤ p := by omega
    have hcast : ((2 * N + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
    linarith
  have hmain : (1 - ε) * Real.sqrt (M : ℝ) ≤ (p : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by
    by_cases hε1 : ε ≤ 1
    · have hnonneg : 0 ≤ 1 - ε := by linarith
      have h1 : (1 - ε) * Real.sqrt (M : ℝ) ≤ (1 - ε) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le hnonneg
      have h2 : (1 - ε) * (p : ℝ) ≤ (p : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by linarith
      exact h1.trans h2
    · have hneg : 1 - ε < 0 := by linarith
      have hlt0 : (1 - ε) * Real.sqrt (M : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _)
      exact hlt0.trans hKnonneg
  have hunion_real : (p : ℝ) - ((2 * N + 1 : ℕ) : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ) := by
    have h1 : ((p - (2 * N + 1) : ℕ) : ℝ) ≤ (((A ∪ B).card : ℕ) : ℝ) := by
      exact_mod_cast hunion_ge
    have hle : (2 * N + 1 : ℕ) ≤ p := by omega
    have h2 : ((p - (2 * N + 1) : ℕ) : ℝ) = (p : ℝ) - ((2 * N + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
    linarith
  refine ⟨M, hMgtN, B, hBrange, hSidonAB, ?_⟩
  exact hmain.trans hunion_real

end DensityOneSmall

end Erdos44Quantitative
