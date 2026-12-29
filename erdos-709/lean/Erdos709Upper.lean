import FormalConjectures.ErdosProblems.«709»
import Mathlib.Combinatorics.Hall.Basic

/-!
# Improved Upper Bounds for Erdős Problem #709 via Iterated Arithmetic Projections

We formally prove against the exact upstream definitions in
`FormalConjectures.ErdosProblems.«709»` (`Erdos709.f`, `Erdos709.IsAdmissible`,
`Erdos709.HasDistinctMultiples`):

1. `erdos_709_f_le_of_SD` & `erdos_709_isBigO_of_SD`: A general bridge showing
   that any nonempty finite rational slope sum-difference bound `HasSD R β C`
   (for `R : Finset ℚ`, `1 < β`, `0 < C`) implies an explicit all-`n` upper bound
   on `Erdos709.f n` with exponent `1 - 1 / β`, and
   `Erdos709.f =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / β))`.
2. `hasSD_step`: A self-contained, elementary finite-combinatorics formalization
   of Katz–Tao's iterated popularity step (J. Anal. Math. 2002, Lemma 3.4 /
   Corollary 3.5), transforming `HasSD R₀ β C₀` into
   `HasSD R ((4*β - 1)/(2*β)) ((C₀ * 2^(|R₀|*(β+1)))^(1/(2*β)))`.
3. `erdos_709_five_twelfths`: Instantiating two steps with the 8 integer slopes
   `{-9, -5, -3, -2, -1, 0, 1, 3}` (span `L = 13`) yields the explicit all-`n`
   bound `Erdos709.f n ≤ 13 * ⌈2^(25/12) * n^(5/12)⌉` (`5/12 < 3/7`).
4. `erdos_709_sqrt2_minus_one`: Iterating `hasSD_step` for all `k : ℕ` yields
   `∀ ε > 0, Erdos709.f =O[atTop] (fun n => (n : ℝ) ^ (Real.sqrt 2 - 1 + ε))`,
   strictly improving the `O(n^(3/7))` bound (`√2 - 1 ≈ 0.41421 < 3/7 ≈ 0.42857`).
-/

open Finset Filter Asymptotics Real

namespace Erdos709Upper

/- ### Part 1: Hall's Marriage Theorem & One-Block Multiples -/

/-- The neighborhood of `S` in `Erdos709.window start length` under divisibility. -/
def divNbr (start length : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Erdos709.window start length).filter (fun x => ∃ a ∈ S, a ∣ x)

lemma divNbr_eq_biUnion (start length : ℕ) (S : Finset ℕ) :
    divNbr start length S =
      S.biUnion (fun a => (Erdos709.window start length).filter (fun x => a ∣ x)) := by
  ext x
  simp [divNbr, Finset.mem_biUnion, Finset.mem_filter]
  tauto

/-- Hall's criterion for `Erdos709.HasDistinctMultiples`. -/
theorem hasDistinctMultiples_of_hall (A : Finset ℕ) (start length : ℕ)
    (hhall : ∀ S ⊆ A, S.card ≤ (divNbr start length S).card) :
    Erdos709.HasDistinctMultiples A start length := by
  classical
  let t : {a : ℕ // a ∈ A} → Finset ℕ :=
    fun a => (Erdos709.window start length).filter (fun x => (a : ℕ) ∣ x)
  have hcond : ∀ s : Finset {a : ℕ // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset ℕ := s.image Subtype.val
    have hSA : S ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hcard : S.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hbi : s.biUnion t = divNbr start length S := by
      rw [divNbr_eq_biUnion]
      ext x
      simp [t, S, Finset.mem_biUnion, Finset.mem_image]
    rw [hbi, ← hcard]
    exact hhall S hSA
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    have := hfinj hab
    exact congrArg Subtype.val this
  · intro a ha
    simp only [ha, dite_true]
    have hmem := hfmem ⟨a, ha⟩
    simp only [t, Finset.mem_filter] at hmem
    exact hmem

/-- The canonical first multiple of `d` in `Erdos709.window start M`. -/
def firstMult (start d : ℕ) : ℕ := start + (d - start % d)

lemma firstMult_dvd {start d : ℕ} (hd : 0 < d) : d ∣ firstMult start d := by
  have hr : start % d < d := Nat.mod_lt start hd
  have heq : start % d + d * (start / d) = start := by
    simpa [Nat.mul_comm] using Nat.mod_add_div start d
  refine ⟨start / d + 1, ?_⟩
  unfold firstMult
  have : start + (d - start % d) = d * (start / d) + d := by omega
  linarith

lemma firstMult_add_mul_mem_divNbr {S : Finset ℕ} {M L start d j : ℕ}
    (hdS : d ∈ S) (hdpos : 0 < d) (hdM : d ≤ M) (hj : j < L) :
    firstMult start d + j * d ∈ divNbr start (L * M) S := by
  have hr : start % d < d := Nat.mod_lt start hdpos
  have h1 : start + 1 ≤ firstMult start d + j * d := by
    unfold firstMult
    omega
  have h2 : firstMult start d + j * d ≤ start + L * M := by
    have hmul : (j + 1) * d ≤ L * M := Nat.mul_le_mul (by omega) hdM
    have hstep : firstMult start d + j * d ≤ start + (j + 1) * d := by
      unfold firstMult
      have : d - start % d ≤ d := Nat.sub_le d (start % d)
      nlinarith
    omega
  simp only [divNbr, Erdos709.window, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨h1, h2⟩, ⟨d, hdS, ?_⟩⟩
  exact dvd_add (firstMult_dvd hdpos) (dvd_mul_left d j)

/-- Disjointness of consecutive `B`-blocks. -/
lemma divNbr_block_disjoint {S : Finset ℕ} {start B i j : ℕ} (hij : i ≠ j) :
    Disjoint (divNbr (start + i * B) B S) (divNbr (start + j * B) B S) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [divNbr, Erdos709.window, Finset.mem_filter, Finset.mem_Icc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i + 1) * B ≤ j * B := Nat.mul_le_mul_right B hlt
    nlinarith [hxi.1.2, hxj.1.1]
  · have : (j + 1) * B ≤ i * B := Nat.mul_le_mul_right B hgt
    nlinarith [hxj.1.2, hxi.1.1]

/-- Sum of disjoint block neighborhoods is bounded by the total neighborhood. -/
lemma sum_divNbr_le_total (S : Finset ℕ) (start B k : ℕ) :
    ∑ i ∈ Finset.range k, (divNbr (start + i * B) B S).card ≤
      (divNbr start (k * B) S).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rw [Finset.mem_range] at hi
    simp only [divNbr, Erdos709.window, Finset.mem_filter, Finset.mem_Icc] at hxi ⊢
    refine ⟨⟨by omega, ?_⟩, hxi.2⟩
    have : (i + 1) * B ≤ k * B := Nat.mul_le_mul_right B hi
    nlinarith [hxi.1.2]
  · intro i _ j _ hij
    exact divNbr_block_disjoint hij

/- ### Part 2: Finite-Slope Sum-Difference Property (`HasSD`) & Bridge to Erdős #709 -/

/-- Projection along rational slope `r`: `π r (a, b) = a + r * b`. -/
def proj (r : ℚ) (g : ℚ × ℚ) : ℚ := g.1 + r * g.2

/-- Maximum projection size of `G` across all slopes in `R`. -/
def maxProj (R : Finset ℚ) (G : Finset (ℚ × ℚ)) : ℕ :=
  R.sup (fun r => (G.image (proj r)).card)

/-- Finite-slope sum-difference bound `SD(R, β, C)` with target slope `∞` (`Prod.snd`). -/
def HasSD (R : Finset ℚ) (β C : ℝ) : Prop :=
  1 < β ∧ 0 < C ∧
    ∀ G : Finset (ℚ × ℚ), (G : Set (ℚ × ℚ)).InjOn Prod.snd →
      (G.card : ℝ) ≤ C * (maxProj R G : ℝ) ^ β

/-- Common denominator of a finite set of rationals (always positive). -/
def commonDen (R : Finset ℚ) : ℕ := R.prod (fun r => r.den)

lemma commonDen_pos (R : Finset ℚ) : 0 < commonDen R := by
  unfold commonDen
  exact Finset.prod_pos (fun r _ => r.pos)

/-- Scaled integer value `r * commonDen R` as an `ℤ`. -/
def scaledInt (R : Finset ℚ) (r : ℚ) : ℤ :=
  r.num * ((commonDen R / r.den : ℕ) : ℤ)

lemma scaledInt_cast {R : Finset ℚ} {r : ℚ} (hr : r ∈ R) :
    (scaledInt R r : ℚ) = r * (commonDen R : ℚ) := by
  unfold scaledInt
  have hdvd : r.den ∣ commonDen R := Finset.dvd_prod_of_mem (fun x : ℚ => x.den) hr
  have hq : ((commonDen R / r.den : ℕ) : ℚ) * (r.den : ℚ) = (commonDen R : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  calc
    ((r.num * ((commonDen R / r.den : ℕ) : ℤ) : ℤ) : ℚ)
        = (r.num : ℚ) * ((commonDen R / r.den : ℕ) : ℚ) := by
          rw [Int.cast_mul, Int.cast_natCast]
    _ = ((r.num : ℚ) / (r.den : ℚ)) * (((commonDen R / r.den : ℕ) : ℚ) * (r.den : ℚ)) := by
          field_simp [hden0]
    _ = r * (commonDen R : ℚ) := by rw [hq, Rat.num_div_den]

/-- Cleared integer block span `L(R) = (max - min) + 1 ≥ 1` for a nonempty `R : Finset ℚ`. -/
def slopeSpan (R : Finset ℚ) (hR : R.Nonempty) : ℕ :=
  (R.sup' hR (scaledInt R) - R.inf' hR (scaledInt R)).toNat + 1

lemma slopeSpan_pos (R : Finset ℚ) (hR : R.Nonempty) : 0 < slopeSpan R hR := by
  unfold slopeSpan; omega

/-- One-block lower bound from `HasSD R β C`: `|S| ≤ C * |divNbr start (L*M) S|^β`. -/
theorem one_block_of_SD {R : Finset ℚ} {β C : ℝ} (hR : R.Nonempty) (hSD : HasSD R β C)
    {S : Finset ℕ} {M start : ℕ} (hS2 : ∀ a ∈ S, 2 ≤ a) (hSM : ∀ a ∈ S, a ≤ M) :
    (S.card : ℝ) ≤ C * ((divNbr start (slopeSpan R hR * M) S).card : ℝ) ^ β := by
  classical
  let Q := commonDen R
  have hQpos : 0 < Q := commonDen_pos R
  have hQne : (Q : ℚ) ≠ 0 := by exact_mod_cast hQpos.ne'
  let zmin : ℤ := R.inf' hR (scaledInt R)
  let L := slopeSpan R hR
  let emb : ℕ → ℚ × ℚ := fun d =>
    ((firstMult start d : ℚ) - (zmin : ℚ) * (d : ℚ), (Q : ℚ) * (d : ℚ))
  let G : Finset (ℚ × ℚ) := S.image emb
  have hemb_snd_inj : Set.InjOn (Prod.snd ∘ emb) (S : Set ℕ) := by
    intro d₁ _ d₂ _ h
    simp only [Function.comp_apply, emb] at h
    have : (d₁ : ℚ) = (d₂ : ℚ) := mul_left_cancel₀ hQne h
    exact_mod_cast this
  have hemb_inj : Set.InjOn emb (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ h
    exact hemb_snd_inj hd₁ hd₂ (congrArg Prod.snd h)
  have hGsnd : (G : Set (ℚ × ℚ)).InjOn Prod.snd := by
    intro g₁ hg₁ g₂ hg₂ h
    simp only [Finset.mem_coe, G, Finset.mem_image] at hg₁ hg₂
    rcases hg₁ with ⟨d₁, hd₁, rfl⟩
    rcases hg₂ with ⟨d₂, hd₂, rfl⟩
    have hd : d₁ = d₂ := hemb_snd_inj hd₁ hd₂ h
    rw [hd]
  have hGcard : G.card = S.card := Finset.card_image_of_injOn hemb_inj
  have hmax : maxProj R G ≤ (divNbr start (L * M) S).card := by
    unfold maxProj
    apply Finset.sup_le
    intro r hr
    let j : ℕ := (scaledInt R r - zmin).toNat
    have hzge : zmin ≤ scaledInt R r := Finset.inf'_le (scaledInt R) hr
    have hzle : scaledInt R r ≤ R.sup' hR (scaledInt R) := Finset.le_sup' (scaledInt R) hr
    have hjlt : j < L := by
      dsimp [j, L, slopeSpan]
      omega
    have hjcast : (j : ℚ) = (scaledInt R r : ℚ) - (zmin : ℚ) := by
      have : (j : ℤ) = scaledInt R r - zmin := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hsub : G.image (proj r) ⊆ (divNbr start (L * M) S).image (Nat.cast : ℕ → ℚ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
      rcases Finset.mem_image.mp hg with ⟨d, hdS, rfl⟩
      refine Finset.mem_image.mpr ⟨firstMult start d + j * d, ?_, ?_⟩
      · have hd2 := hS2 d hdS
        exact firstMult_add_mul_mem_divNbr hdS (by omega) (hSM d hdS) hjlt
      · simp only [proj, emb]
        have hsc := scaledInt_cast hr
        have h1 : ((firstMult start d + j * d : ℕ) : ℚ) =
            (firstMult start d : ℚ) + (j : ℚ) * (d : ℚ) := by push_cast; ring
        rw [h1, hjcast, hsc]
        ring
    calc
      (G.image (proj r)).card ≤ ((divNbr start (L * M) S).image (Nat.cast : ℕ → ℚ)).card :=
        Finset.card_le_card hsub
      _ ≤ (divNbr start (L * M) S).card := Finset.card_image_le
  have hbound := hSD.2.2 G hGsnd
  rw [hGcard] at hbound
  have hβ0 : 0 ≤ β := by linarith [hSD.1]
  have hpow : (maxProj R G : ℝ) ^ β ≤ ((divNbr start (L * M) S).card : ℝ) ^ β :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmax) hβ0
  exact hbound.trans (mul_le_mul_of_nonneg_left hpow hSD.2.1.le)

/-- General bridge theorem: `HasSD R β C` implies an explicit `IsAdmissible` & `Erdos709.f` upper bound. -/
theorem erdos_709_admissible_of_SD {R : Finset ℚ} {β C : ℝ} (hR : R.Nonempty) (hSD : HasSD R β C)
    {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : C * (n : ℝ) ^ (β - 1) ≤ (k : ℝ) ^ β) :
    Erdos709.IsAdmissible n ((k * slopeSpan R hR : ℕ) : ℝ) := by
  intro A hAcard hA2 start length hlen
  let L := slopeSpan R hR
  let M := A.sup id
  have hAM : ∀ a ∈ A, a ≤ M := fun a ha => Finset.le_sup (f := id) ha
  have hlen_nat : k * (L * M) ≤ length := by
    have hcast : ((k * L * M : ℕ) : ℝ) ≤ (length : ℝ) := by
      have : ((k * L * M : ℕ) : ℝ) = ((k * L : ℕ) : ℝ) * (M : ℝ) := by push_cast; ring
      rw [this]; exact hlen
    have : k * L * M ≤ length := by exact_mod_cast hcast
    simpa [Nat.mul_assoc] using this
  apply Erdos709.matching_mono_length A start (k * (L * M)) length hlen_nat
  apply hasDistinctMultiples_of_hall
  intro S hSA
  by_cases hS0 : S.card = 0
  · omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
  have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := by
    have : S.card ≤ n := hAcard ▸ Finset.card_le_card hSA
    exact_mod_cast this
  have hβpos : 0 < β := by linarith [hSD.1]
  have hβ1 : 0 ≤ β - 1 := by linarith [hSD.1]
  have hblock : ∀ i ∈ Finset.range k, S.card ≤ k * (divNbr (start + i * (L * M)) (L * M) S).card := by
    intro i _
    have h1 := one_block_of_SD hR hSD
      (fun a ha => hA2 a (hSA ha)) (fun a ha => hAM a (hSA ha)) (start := start + i * (L * M))
    set r := (divNbr (start + i * (L * M)) (L * M) S).card
    have h2 : (S.card : ℝ) ^ β ≤ ((k : ℝ) * (r : ℝ)) ^ β := by
      have hsplit : (S.card : ℝ) ^ β = (S.card : ℝ) * (S.card : ℝ) ^ (β - 1) := by
        rw [← Real.rpow_one_add' hSpos.le (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
        ring_nf
      rw [hsplit, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg r)]
      have h3 : (S.card : ℝ) ^ (β - 1) ≤ (n : ℝ) ^ (β - 1) :=
        Real.rpow_le_rpow hSpos.le hS_le_n hβ1
      calc
        (S.card : ℝ) * (S.card : ℝ) ^ (β - 1)
            ≤ (C * (r : ℝ) ^ β) * (n : ℝ) ^ (β - 1) :=
              mul_le_mul h1 h3 (Real.rpow_nonneg hSpos.le _)
                (mul_nonneg hSD.2.1.le (Real.rpow_nonneg (Nat.cast_nonneg r) _))
        _ = (C * (n : ℝ) ^ (β - 1)) * (r : ℝ) ^ β := by ring
        _ ≤ (k : ℝ) ^ β * (r : ℝ) ^ β :=
              mul_le_mul_of_nonneg_right hkn (Real.rpow_nonneg (Nat.cast_nonneg r) _)
    have hreal : (S.card : ℝ) ≤ (k : ℝ) * (r : ℝ) := by
      by_contra hlt
      push Not at hlt
      have := Real.rpow_lt_rpow (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg r)) hlt hβpos
      linarith
    exact_mod_cast hreal
  have hsum : k * S.card ≤ k * ∑ i ∈ Finset.range k, (divNbr (start + i * (L * M)) (L * M) S).card := by
    calc
      k * S.card = ∑ _i ∈ Finset.range k, S.card := by simp
      _ ≤ ∑ i ∈ Finset.range k, k * (divNbr (start + i * (L * M)) (L * M) S).card :=
            Finset.sum_le_sum hblock
      _ = k * ∑ i ∈ Finset.range k, (divNbr (start + i * (L * M)) (L * M) S).card := by
            rw [Finset.mul_sum]
  have hle_sum : S.card ≤ ∑ i ∈ Finset.range k, (divNbr (start + i * (L * M)) (L * M) S).card :=
    Nat.le_of_mul_le_mul_left hsum (by omega)
  exact hle_sum.trans (sum_divNbr_le_total S start (L * M) k)

/-- Any admissible constant for `n ≥ 1` is non-negative. -/
lemma isAdmissible_nonneg {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : Erdos709.IsAdmissible n c) :
    0 ≤ c := by
  by_contra hcneg
  push Not at hcneg
  let A : Finset ℕ := (Finset.range n).image (fun i => i + 2)
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hA2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; omega
  have hlen : c * ((A.sup id : ℕ) : ℝ) ≤ (0 : ℕ) := by
    have : (0 : ℝ) ≤ ((A.sup id : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨choice, _, hch⟩ := hc A hAcard hA2 0 0 hlen
  have h2mem : 2 ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hwin := (hch 2 h2mem).1
  simp only [Erdos709.window, Finset.mem_Icc] at hwin
  omega

/-- `IsAdmissible n c` is bounded below by `0` for `n ≥ 1`. -/
lemma bddBelow_isAdmissible {n : ℕ} (hn : 1 ≤ n) :
    BddBelow {c : ℝ | Erdos709.IsAdmissible n c} :=
  ⟨0, fun _ hc => isAdmissible_nonneg hn hc⟩

/-- Explicit all-`n` upper bound on `Erdos709.f n` from any `HasSD R β C`. -/
theorem erdos_709_f_le_of_SD {R : Finset ℚ} {β C : ℝ} (hR : R.Nonempty) (hSD : HasSD R β C)
    {n : ℕ} (hn : 1 ≤ n) :
    Erdos709.f n ≤
      ((Nat.ceil (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β)) * slopeSpan R hR : ℕ) : ℝ) := by
  have hβpos : 0 < β := by linarith [hSD.1]
  have hval_pos : 0 < C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos hSD.2.1 _
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set k := Nat.ceil (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β))
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hval_pos
  have hkge : C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) ≤ (k : ℝ) := Nat.le_ceil _
  have hkn : C * (n : ℝ) ^ (β - 1) ≤ (k : ℝ) ^ β := by
    have hpow := Real.rpow_le_rpow hval_pos.le hkge hβpos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hSD.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul hSD.2.1.le, ← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
    have h1 : (1 / β) * β = 1 := by field_simp [hβpos.ne']
    have h2 : (1 - 1 / β) * β = β - 1 := by field_simp [hβpos.ne']
    rw [h1, Real.rpow_one, h2] at hpow
    exact hpow
  exact csInf_le (bddBelow_isAdmissible hn) (erdos_709_admissible_of_SD hR hSD hn hk1 hkn)

/-- `Erdos709.f n` is non-negative for all `n`. -/
lemma erdos_709_f_nonneg (n : ℕ) : 0 ≤ Erdos709.f n := by
  by_cases hn : 1 ≤ n
  · exact Real.sInf_nonneg (fun _ hc => isAdmissible_nonneg hn hc)
  · have hn0 : n = 0 := by omega
    subst hn0
    have huniv : {c : ℝ | Erdos709.IsAdmissible 0 c} = Set.univ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro A hA _ start length _
      have hAe : A = ∅ := Finset.card_eq_zero.mp hA
      subst hAe
      exact ⟨fun _ => 0, by simp, by simp⟩
    rw [Erdos709.f, huniv, Real.sInf_univ]

/-- Asymptotic bridge: `HasSD R β C` implies `Erdos709.f =O[atTop] (fun n => n^(1 - 1/β))`. -/
theorem erdos_709_isBigO_of_SD {R : Finset ℚ} {β C : ℝ} (hR : R.Nonempty) (hSD : HasSD R β C) :
    Erdos709.f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 - 1 / β)) := by
  have hβpos : 0 < β := by linarith [hSD.1]
  have hexp_pos : 0 < 1 - 1 / β := by
    rw [sub_pos, div_lt_one hβpos]
    exact hSD.1
  let K : ℝ := (C ^ (1 / β) + 1) * (slopeSpan R hR : ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / β) := Real.one_le_rpow hn1 hexp_pos.le
  have hle := erdos_709_f_le_of_SD hR hSD hn
  have hceil : (Nat.ceil (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β)) : ℝ) ≤
      C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) + 1 := by
    have hnn : 0 ≤ C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) :=
      mul_nonneg (Real.rpow_nonneg hSD.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact (Nat.ceil_lt_add_one hnn).le
  have hfn_nn : 0 ≤ Erdos709.f n := erdos_709_f_nonneg n
  rw [Real.norm_of_nonneg hfn_nn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    Erdos709.f n ≤ ((Nat.ceil (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β)) * slopeSpan R hR : ℕ) : ℝ) := hle
    _ = (Nat.ceil (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β)) : ℝ) * (slopeSpan R hR : ℝ) := by push_cast; ring
    _ ≤ (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) + 1) * (slopeSpan R hR : ℝ) :=
          mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
    _ ≤ (C ^ (1 / β) * (n : ℝ) ^ (1 - 1 / β) + (n : ℝ) ^ (1 - 1 / β)) * (slopeSpan R hR : ℝ) := by
          gcongr
    _ = K * (n : ℝ) ^ (1 - 1 / β) := by dsimp [K]; ring

/- ### Part 3: Finite Combinatorics — Cauchy–Schwarz & Iterated Popularity -/

/-- Decomposing `|G|` as the sum of fiber sizes over `G.image f`. -/
lemma card_eq_sum_card_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    G.card = ∑ y ∈ G.image f, (G.filter (fun x => f x = y)).card := by
  have hbi : G = (G.image f).biUnion (fun y => G.filter (fun x => f x = y)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩
    · rintro ⟨_, -, hx, -⟩
      exact hx
  conv_lhs => rw [hbi]
  rw [Finset.card_biUnion]
  intro y₁ _ y₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Fiber Cauchy–Schwarz: `|G|^2 ≤ |f(G)| * |{(x, y) ∈ G × G : f x = f y}|`. -/
lemma fiber_cauchy_schwarz {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    (G.card : ℝ) ^ 2 ≤
      ((G.image f).card : ℝ) * (((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
  have hsum : (G.card : ℝ) = ∑ y ∈ G.image f, ((G.filter (fun x => f x = y)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fibers G f
  have hsq : (((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card : ℝ) =
      ∑ y ∈ G.image f, ((G.filter (fun x => f x = y)).card : ℝ) ^ 2 := by
    have hnat : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card =
        ∑ y ∈ G.image f, (G.filter (fun x => f x = y)).card ^ 2 := by
      have hbi : (G ×ˢ G).filter (fun p => f p.1 = f p.2) =
          (G.image f).biUnion (fun y => (G.filter (fun x => f x = y)) ×ˢ (G.filter (fun x => f x = y))) := by
        ext ⟨x₁, x₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx₁, hx₂⟩, hEq⟩
          exact ⟨f x₁, ⟨x₁, hx₁, rfl⟩, ⟨hx₁, rfl⟩, ⟨hx₂, hEq.symm⟩⟩
        · rintro ⟨y, -, ⟨hx₁, h1⟩, ⟨hx₂, h2⟩⟩
          exact ⟨⟨hx₁, hx₂⟩, h1.trans h2.symm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_product, sq]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x₁, x₂⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    exact_mod_cast hnat
  rw [hsum, hsq]
  exact sq_sum_le_card_mul_sum_sq

/-- Single-step popularity refinement in pure `ℕ` arithmetic. -/
lemma popularity_step {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (f : α → β) {B : ℕ} (hB : 0 < B) (himg : (X.image f).card ≤ B) :
    ∃ X' ⊆ X, X.card ≤ 2 * X'.card ∧
      ∀ x ∈ X', X.card ≤ 2 * B * (X.filter (fun y => f y = f x)).card := by
  let P : α → Prop := fun x => X.card ≤ 2 * B * (X.filter (fun y => f y = f x)).card
  let : DecidablePred P := fun x => inferInstanceAs (Decidable (X.card ≤ _))
  let X' := X.filter P
  let Xbad := X.filter (fun x => ¬ P x)
  refine ⟨X', Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  have hsplit : X'.card + Xbad.card = X.card := Finset.card_filter_add_card_filter_not P
  have hbad_bound : 2 * B * Xbad.card ≤ B * X.card := by
    have hfib := card_eq_sum_card_fibers Xbad f
    rw [hfib, Finset.mul_sum]
    calc
      ∑ y ∈ Xbad.image f, 2 * B * (Xbad.filter (fun z => f z = y)).card
          ≤ ∑ _y ∈ Xbad.image f, X.card := by
            apply Finset.sum_le_sum
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            have hnotP : ¬ P x := (Finset.mem_filter.mp hx).2
            have hsub : Xbad.filter (fun z => f z = f x) ⊆ X.filter (fun z => f z = f x) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            have hle : (Xbad.filter (fun z => f z = f x)).card ≤ (X.filter (fun z => f z = f x)).card :=
              Finset.card_le_card hsub
            dsimp [P] at hnotP
            have : 2 * B * (X.filter (fun z => f z = f x)).card < X.card := Nat.lt_of_not_ge hnotP
            exact le_trans (Nat.mul_le_mul_left (2 * B) hle) this.le
      _ = (Xbad.image f).card * X.card := by simp
      _ ≤ B * X.card := by
            apply Nat.mul_le_mul_right
            exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans himg
  have h2bad : 2 * Xbad.card ≤ X.card := by
    have : B * (2 * Xbad.card) ≤ B * X.card := by linarith
    exact Nat.le_of_mul_le_mul_left this hB
  omega

/-- Iterated popularity refinement over a list of maps `fs`. -/
lemma iterated_popularity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (fs : List (α → β)) :
    ∀ (X : Finset α) (B : ℕ), 0 < B → (∀ f ∈ fs, (X.image f).card ≤ B) →
      ∃ X' ⊆ X, X.card ≤ 2 ^ fs.length * X'.card ∧
        ∀ f ∈ fs, ∀ x ∈ X', X.card ≤ 2 ^ fs.length * B * (X.filter (fun y => f y = f x)).card := by
  induction fs with
  | nil =>
    intro X _ _ _
    exact ⟨X, Subset.rfl, by simp, by simp⟩
  | cons f rest ih =>
    intro X B hB himg
    have hf : (X.image f).card ≤ B := himg f (List.mem_cons_self ..)
    obtain ⟨X₁, hX₁sub, hX₁card, hX₁fib⟩ := popularity_step X f hB hf
    have hrest : ∀ g ∈ rest, (X₁.image g).card ≤ B := fun g hg =>
      (Finset.card_le_card (Finset.image_subset_image hX₁sub)).trans (himg g (List.mem_cons_of_mem f hg))
    obtain ⟨X', hX'sub, hX'card, hX'fib⟩ := ih X₁ B hB hrest
    refine ⟨X', hX'sub.trans hX₁sub, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ']
      calc
        X.card ≤ 2 * X₁.card := hX₁card
        _ ≤ 2 * (2 ^ rest.length * X'.card) := Nat.mul_le_mul_left 2 hX'card
        _ = 2 * 2 ^ rest.length * X'.card := by ring
    · intro g hg x hx
      simp only [List.length_cons, pow_succ']
      rcases List.mem_cons.mp hg with rfl | hgrest
      · have h1 := hX₁fib x (hX'sub hx)
        have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by omega)
        calc
          X.card ≤ 2 * B * (X.filter (fun y => g y = g x)).card := h1
          _ = 1 * (2 * B * (X.filter (fun y => g y = g x)).card) := by ring
          _ ≤ 2 ^ rest.length * (2 * B * (X.filter (fun y => g y = g x)).card) :=
                Nat.mul_le_mul_right _ hpow
          _ = 2 * 2 ^ rest.length * B * (X.filter (fun y => g y = g x)).card := by ring
      · have h1 := hX'fib g hgrest x hx
        have hsub : X₁.filter (fun y => g y = g x) ⊆ X.filter (fun y => g y = g x) :=
          Finset.filter_subset_filter _ hX₁sub
        have hle := Finset.card_le_card hsub
        calc
          X.card ≤ 2 * X₁.card := hX₁card
          _ ≤ 2 * (2 ^ rest.length * B * (X₁.filter (fun y => g y = g x)).card) :=
                Nat.mul_le_mul_left 2 h1
          _ ≤ 2 * (2 ^ rest.length * B * (X.filter (fun y => g y = g x)).card) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hle)
          _ = 2 * 2 ^ rest.length * B * (X.filter (fun y => g y = g x)).card := by ring

/-- Pigeonhole on fiber sums: if `|V| ≤ M * |V'|` and `V' ⊆ V` is nonempty, some `ν`-fiber
    satisfies `|V ∩ ν⁻¹(ν₀)| ≤ M * |V' ∩ ν⁻¹(ν₀)|` and is nonempty in `V'`. -/
lemma fiber_pigeonhole {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {V V' : Finset α} (hsub : V' ⊆ V) (hV'ne : V'.Nonempty) (ν : α → γ)
    {M : ℕ} (hcard : V.card ≤ M * V'.card) :
    ∃ ν₀, (V'.filter (fun v => ν v = ν₀)).Nonempty ∧
      (V.filter (fun v => ν v = ν₀)).card ≤ M * (V'.filter (fun v => ν v = ν₀)).card := by
  by_contra h
  push Not at h
  have hlt : ∑ ν₀ ∈ V.image ν, M * (V'.filter (fun v => ν v = ν₀)).card <
      ∑ ν₀ ∈ V.image ν, (V.filter (fun v => ν v = ν₀)).card := by
    apply Finset.sum_lt_sum
    · intro ν₀ _
      by_cases hne : (V'.filter (fun v => ν v = ν₀)).Nonempty
      · exact (h ν₀ hne).le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    · obtain ⟨v₀, hv₀⟩ := hV'ne
      refine ⟨ν v₀, Finset.mem_image_of_mem ν (hsub hv₀), ?_⟩
      exact h (ν v₀) ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, rfl⟩⟩
  have hsumV : ∑ ν₀ ∈ V.image ν, (V.filter (fun v => ν v = ν₀)).card = V.card :=
    (card_eq_sum_card_fibers V ν).symm
  have hsumV' : ∑ ν₀ ∈ V.image ν, (V'.filter (fun v => ν v = ν₀)).card = V'.card := by
    have himg : V'.image ν ⊆ V.image ν := Finset.image_subset_image hsub
    rw [← Finset.sum_subset himg]
    · exact (card_eq_sum_card_fibers V' ν).symm
    · intro ν₀ _ hnot
      have hempty : V'.filter (fun v => ν v = ν₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv heq
        exact hnot (Finset.mem_image.mpr ⟨v, hv, heq⟩)
      simp [hempty]
  rw [← Finset.mul_sum, hsumV', hsumV] at hlt
  omega

/- ### Part 4: Base Case & Katz–Tao Lemma 3.4 / Corollary 3.5 Iteration -/

/-- Base case `k = 0`: `HasSD {0, 1} 2 1`. -/
theorem hasSD_base : HasSD ({0, 1} : Finset ℚ) 2 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro G _
  have hinj : Set.InjOn (fun g : ℚ × ℚ => (proj 0 g, proj 1 g)) (G : Set (ℚ × ℚ)) := by
    intro g₁ _ g₂ _ h
    simp only [Prod.mk.injEq, proj, zero_mul, add_zero, one_mul] at h
    ext
    · exact h.1
    · linarith [h.1, h.2]
  have hcard : G.card ≤ (G.image (proj 0)).card * (G.image (proj 1)).card := by
    calc
      G.card = (G.image (fun g => (proj 0 g, proj 1 g))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((G.image (proj 0)) ×ˢ (G.image (proj 1))).card := by
            apply Finset.card_le_card
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg, Finset.mem_image_of_mem _ hg⟩
      _ = (G.image (proj 0)).card * (G.image (proj 1)).card := Finset.card_product _ _
  have h0 : (G.image (proj 0)).card ≤ maxProj {0, 1} G :=
    Finset.le_sup (f := fun r => (G.image (proj r)).card) (by simp)
  have h1 : (G.image (proj 1)).card ≤ maxProj {0, 1} G :=
    Finset.le_sup (f := fun r => (G.image (proj r)).card) (by simp)
  have hnat : G.card ≤ maxProj {0, 1} G * maxProj {0, 1} G := hcard.trans (Nat.mul_le_mul h0 h1)
  have hreal : (G.card : ℝ) ≤ (maxProj {0, 1} G : ℝ) ^ (2 : ℕ) := by
    rw [sq]; exact_mod_cast hnat
  simpa using hreal

/-- Dual slope formula for Katz–Tao Lemma 3.4 with target slope `∞`. -/
def dualSlope (r0 rstar s r : ℚ) : ℚ := r0 + (r - r0) / (s * (r - rstar))

/-- Exact linear identity linking `π_r(g)`, `π_{r'}(g')`, and `ν(g, g') = s * π_{r*}(g) + g'.2`
    whenever `π_{r0}(g) = π_{r0}(g')`. -/
lemma dual_slope_identity {r0 rstar s r : ℚ} (hr0 : r ≠ r0) (hrs : r ≠ rstar) (hs : s ≠ 0)
    {g g' : ℚ × ℚ} (hV : proj r0 g = proj r0 g') :
    let x := s * (rstar - r0) / (r - r0)
    let y := s * (r - rstar) / (r - r0)
    x * proj r g + y * proj (dualSlope r0 rstar s r) g' = s * proj rstar g + g'.2 := by
  dsimp only [proj, dualSlope]
  have h1 : r - r0 ≠ 0 := sub_ne_zero.mpr hr0
  have h2 : r - rstar ≠ 0 := sub_ne_zero.mpr hrs
  have hV' : g'.1 = g.1 + r0 * g.2 - r0 * g'.2 := by
    simp only [proj] at hV
    linarith
  rw [hV']
  field_simp [h1, h2, hs]
  ring

/-- The Katz–Tao Lemma 3.4 / Corollary 3.5 recursive step with explicit rational slopes and constant. -/
theorem hasSD_step {R₀ : Finset ℚ} {β C₀ : ℝ} (hSD : HasSD R₀ β C₀)
    {r0 rstar s : ℚ} (hr0 : r0 ∉ R₀) (hrs : rstar ∉ R₀) (h0s : r0 ≠ rstar) (hs : s ≠ 0) :
    HasSD (R₀ ∪ {r0, rstar} ∪ R₀.image (dualSlope r0 rstar s))
      ((4 * β - 1) / (2 * β))
      ((C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1))) ^ (1 / (2 * β))) := by
  classical
  let R := R₀ ∪ {r0, rstar} ∪ R₀.image (dualSlope r0 rstar s)
  have hβ1 : 1 < β := hSD.1
  have hβpos : 0 < β := by linarith
  have h2βpos : 0 < 2 * β := by linarith
  have hβnext_gt1 : 1 < (4 * β - 1) / (2 * β) := by
    rw [one_lt_div h2βpos]; linarith
  have hC0pos : 0 < C₀ := hSD.2.1
  have hCnext_pos : 0 < (C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1))) ^ (1 / (2 * β)) :=
    Real.rpow_pos_of_pos (mul_pos hC0pos (Real.rpow_pos_of_pos (by norm_num) _)) _
  refine ⟨hβnext_gt1, hCnext_pos, ?_⟩
  intro G hGsnd
  by_cases hGempty : G = ∅
  · subst hGempty
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hCnext_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGempty
  set N := maxProj R G
  have hmem_r0 : r0 ∈ R := by simp [R]
  have hmem_rs : rstar ∈ R := by simp [R]
  have hNpos : 0 < N := by
    have h1 : 0 < (G.image (proj r0)).card := Finset.card_pos.mpr (hGne.image _)
    exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun r => (G.image (proj r)).card) hmem_r0)
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  -- Step 1: V = {(g, g') ∈ G × G : π_{r0}(g) = π_{r0}(g')}
  let V : Finset ((ℚ × ℚ) × (ℚ × ℚ)) := (G ×ˢ G).filter (fun p => proj r0 p.1 = proj r0 p.2)
  have hV_cs : (G.card : ℝ) ^ 2 ≤ (N : ℝ) * (V.card : ℝ) := by
    have hcs := fiber_cauchy_schwarz G (proj r0)
    have hle : ((G.image (proj r0)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun r => (G.image (proj r)).card) hmem_r0
    exact hcs.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have hVpos : 0 < V.card := by
    by_contra h0
    have hV0 : V.card = 0 := by omega
    have hGpos : (0 : ℝ) < (G.card : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast Finset.card_pos.mpr hGne)
    rw [hV0, Nat.cast_zero, mul_zero] at hV_cs
    linarith
  -- Step 2: Iterated popularity on V for fs = [π_{r ⊗ dual r} | r ∈ R₀]
  let fs : List (((ℚ × ℚ) × (ℚ × ℚ)) → ℚ × ℚ) :=
    R₀.toList.map (fun r => fun p => (proj r p.1, proj (dualSlope r0 rstar s r) p.2))
  have hfs_len : fs.length = R₀.card := by
    simp [fs, Finset.length_toList]
  have hfs_img : ∀ f ∈ fs, (V.image f).card ≤ N * N := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨r, hrlist, rfl⟩
    have hr : r ∈ R₀ := Finset.mem_toList.mp hrlist
    have hrR : r ∈ R := by simp [R, hr]
    have hrpR : dualSlope r0 rstar s r ∈ R := by
      simp only [R, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨r, hr, rfl⟩
    have hsub : V.image (fun p => (proj r p.1, proj (dualSlope r0 rstar s r) p.2)) ⊆
        (G.image (proj r)) ×ˢ (G.image (proj (dualSlope r0 rstar s r))) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨g, g'⟩, hgg', rfl⟩
      have hmem := (Finset.mem_filter.mp hgg').1
      rcases Finset.mem_product.mp hmem with ⟨hg, hg'⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg, Finset.mem_image_of_mem _ hg'⟩
    calc
      (V.image _).card ≤ ((G.image (proj r)) ×ˢ (G.image (proj (dualSlope r0 rstar s r)))).card :=
        Finset.card_le_card hsub
      _ = (G.image (proj r)).card * (G.image (proj (dualSlope r0 rstar s r))).card :=
        Finset.card_product _ _
      _ ≤ N * N := Nat.mul_le_mul
        (Finset.le_sup (f := fun r => (G.image (proj r)).card) hrR)
        (Finset.le_sup (f := fun r => (G.image (proj r)).card) hrpR)
  obtain ⟨V', hV'sub, hV'card, hV'fib⟩ :=
    iterated_popularity fs V (N * N) (Nat.mul_pos hNpos hNpos) hfs_img
  rw [hfs_len] at hV'card hV'fib
  have hV'ne : V'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, Finset.card_empty, mul_zero] at hV'card
    omega
  -- Step 3: Pigeonhole over ν(g, g') = s * π_{r*}(g) + g'.2
  let ν : ((ℚ × ℚ) × (ℚ × ℚ)) → ℚ := fun p => s * proj rstar p.1 + p.2.2
  obtain ⟨ν₀, hν'ne, hν_card⟩ := fiber_pigeonhole hV'sub hV'ne ν hV'card
  let F := V.filter (fun p => ν p = ν₀)
  let F' := V'.filter (fun p => ν p = ν₀)
  have hF'subF : F' ⊆ F := Finset.filter_subset_filter _ hV'sub
  -- Key injectivity properties on F:
  -- (a) p ↦ p.1 is injective on F
  have hF_fst_inj : Set.InjOn Prod.fst (F : Set ((ℚ × ℚ) × (ℚ × ℚ))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, F, Finset.mem_filter, V, Finset.mem_product] at hp₁ hp₂
    have h2snd : p₁.2.2 = p₂.2.2 := by
      have hn1 : s * proj rstar p₁.1 + p₁.2.2 = ν₀ := hp₁.2
      have hn2 : s * proj rstar p₂.1 + p₂.2.2 = ν₀ := hp₂.2
      rw [heq] at hn1
      linarith
    have hp2 : p₁.2 = p₂.2 := hGsnd hp₁.1.1.2 hp₂.1.1.2 h2snd
    exact Prod.ext heq hp2
  -- (b) p ↦ proj rstar p.1 is injective on F, so F.card ≤ N
  have hF_rs_inj : Set.InjOn (fun p : (ℚ × ℚ) × (ℚ × ℚ) => proj rstar p.1) (F : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, F, Finset.mem_filter, V, Finset.mem_product] at hp₁ hp₂
    have h2snd : p₁.2.2 = p₂.2.2 := by
      have hn1 : s * proj rstar p₁.1 + p₁.2.2 = ν₀ := hp₁.2
      have hn2 : s * proj rstar p₂.1 + p₂.2.2 = ν₀ := hp₂.2
      dsimp only at heq
      rw [heq] at hn1
      linarith
    have hp2 : p₁.2 = p₂.2 := hGsnd hp₁.1.1.2 hp₂.1.1.2 h2snd
    have hr0eq : proj r0 p₁.1 = proj r0 p₂.1 := by
      rw [hp₁.1.2, hp2, ← hp₂.1.2]
    have hp1 : p₁.1 = p₂.1 := by
      dsimp only at heq
      simp only [proj] at hr0eq heq
      have hdiff : (r0 - rstar) * (p₁.1.2 - p₂.1.2) = 0 := by linarith
      have hb : p₁.1.2 = p₂.1.2 := by
        rcases mul_eq_zero.mp hdiff with hzero | hzero
        · exact absurd (sub_eq_zero.mp hzero) h0s
        · exact sub_eq_zero.mp hzero
      have ha : p₁.1.1 = p₂.1.1 := by
        rw [hb] at hr0eq
        linarith
      exact Prod.ext ha hb
    exact Prod.ext hp1 hp2
  have hF_le_N : F.card ≤ N := by
    have hsub : F.image (fun p => proj rstar p.1) ⊆ G.image (proj rstar) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hpG : p.1 ∈ G := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      exact Finset.mem_image_of_mem _ hpG
    calc
      F.card = (F.image (fun p => proj rstar p.1)).card := (Finset.card_image_of_injOn hF_rs_inj).symm
      _ ≤ (G.image (proj rstar)).card := Finset.card_le_card hsub
      _ ≤ N := Finset.le_sup (f := fun r => (G.image (proj r)).card) hmem_rs
  -- Step 4: Set G' = F'.image Prod.fst ⊆ G; bound its projections for r ∈ R₀!
  let G' : Finset (ℚ × ℚ) := F'.image Prod.fst
  have hG'sub : G' ⊆ G := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hV'sub (Finset.mem_filter.mp hp).1)).1).1
  have hG'card : G'.card = F'.card :=
    Finset.card_image_of_injOn (hF_fst_inj.mono (by exact_mod_cast hF'subF))
  have hG'snd : (G' : Set (ℚ × ℚ)).InjOn Prod.snd := hGsnd.mono (by exact_mod_cast hG'sub)
  -- Crucial fiber bound: for every r ∈ R₀, |π_r(G')| * |V| ≤ 2^|R₀| * N^2 * |F|
  have hG'_proj : ∀ r ∈ R₀, (G'.image (proj r)).card * V.card ≤ 2 ^ R₀.card * (N * N) * F.card := by
    intro r hr
    let φ : ((ℚ × ℚ) × (ℚ × ℚ)) → ℚ × ℚ := fun p => (proj r p.1, proj (dualSlope r0 rstar s r) p.2)
    have hφ_mem : φ ∈ fs := List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩
    have hrne0 : r ≠ r0 := fun h => hr0 (h ▸ hr)
    have hrnes : r ≠ rstar := fun h => hrs (h ▸ hr)
    -- On F', proj r p.1 determines φ p (because ν p = ν₀ and dual_slope_identity has y ≠ 0!)
    have himg_eq : (G'.image (proj r)).card = (F'.image φ).card := by
      have h1 : G'.image (proj r) = (F'.image φ).image Prod.fst := by
        ext y
        simp [G', φ, Finset.mem_image]
      rw [h1]
      apply Finset.card_image_of_injOn
      intro q₁ hq₁ q₂ hq₂ hfst
      simp only [Finset.mem_coe, Finset.mem_image] at hq₁ hq₂
      rcases hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases hq₂ with ⟨p₂, hp₂, rfl⟩
      have hp₁F := hF'subF hp₁
      have hp₂F := hF'subF hp₂
      have hV1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁F).1).2
      have hV2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂F).1).2
      have hν1 : s * proj rstar p₁.1 + p₁.2.2 = ν₀ := (Finset.mem_filter.mp hp₁F).2
      have hν2 : s * proj rstar p₂.1 + p₂.2.2 = ν₀ := (Finset.mem_filter.mp hp₂F).2
      have hid1 := dual_slope_identity hrne0 hrnes hs hV1
      have hid2 := dual_slope_identity hrne0 hrnes hs hV2
      dsimp only at hid1 hid2
      rw [hν1] at hid1
      rw [hν2] at hid2
      have hyne : s * (r - rstar) / (r - r0) ≠ 0 :=
        div_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr hrnes)) (sub_ne_zero.mpr hrne0)
      have hsnd : proj (dualSlope r0 rstar s r) p₁.2 = proj (dualSlope r0 rstar s r) p₂.2 := by
        simp only [φ] at hfst
        have hmul : (s * (r - rstar) / (r - r0)) * proj (dualSlope r0 rstar s r) p₁.2 =
            (s * (r - rstar) / (r - r0)) * proj (dualSlope r0 rstar s r) p₂.2 := by
          rw [hfst] at hid1
          linarith
        exact mul_left_cancel₀ hyne hmul
      exact Prod.ext hfst hsnd
    rw [himg_eq]
    -- Every q ∈ F'.image φ has a φ-fiber inside V that lies COMPLETELY inside F (by dual_slope_identity!)
    -- and has size ≥ |V| / (2^|R₀| * N^2)!
    have hdisj : (F'.image φ).biUnion (fun q => V.filter (fun p => φ p = q)) ⊆ F := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpf⟩
      rcases Finset.mem_image.mp hq with ⟨p₀, hp₀, rfl⟩
      have hpV : p ∈ V := (Finset.mem_filter.mp hpf).1
      have hφeq : φ p = φ p₀ := (Finset.mem_filter.mp hpf).2
      have hp₀F := hF'subF hp₀
      have hidp := dual_slope_identity hrne0 hrnes hs (Finset.mem_filter.mp hpV).2
      have hid0 := dual_slope_identity hrne0 hrnes hs (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀F).1).2
      dsimp only at hidp hid0
      have h1 : proj r p.1 = proj r p₀.1 := congrArg Prod.fst hφeq
      have h2 : proj (dualSlope r0 rstar s r) p.2 = proj (dualSlope r0 rstar s r) p₀.2 :=
        congrArg Prod.snd hφeq
      refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
      change s * proj rstar p.1 + p.2.2 = ν₀
      have hν0 : s * proj rstar p₀.1 + p₀.2.2 = ν₀ := (Finset.mem_filter.mp hp₀F).2
      rw [← hidp, h1, h2, hid0, hν0]
    have hsum_le : ∑ q ∈ F'.image φ, (V.filter (fun p => φ p = q)).card ≤ F.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card hdisj
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc
      (F'.image φ).card * V.card = ∑ _q ∈ F'.image φ, V.card := by simp
      _ ≤ ∑ q ∈ F'.image φ, 2 ^ R₀.card * (N * N) * (V.filter (fun p => φ p = q)).card := by
            apply Finset.sum_le_sum
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨p₀, hp₀, rfl⟩
            exact hV'fib φ hφ_mem p₀ (Finset.mem_filter.mp hp₀).1
      _ = 2 ^ R₀.card * (N * N) * ∑ q ∈ F'.image φ, (V.filter (fun p => φ p = q)).card := by
            rw [Finset.mul_sum]
      _ ≤ 2 ^ R₀.card * (N * N) * F.card := Nat.mul_le_mul_left _ hsum_le
  -- Step 5: Apply induction hypothesis HasSD R₀ β C₀ to G' and combine inequalities!
  have hmaxG' : (maxProj R₀ G' : ℝ) * (V.card : ℝ) ≤
      (2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) := by
    have hnat : maxProj R₀ G' * V.card ≤ 2 ^ R₀.card * (N * N) * F.card := by
      by_cases hR0e : R₀.Nonempty
      · obtain ⟨r, hr, hmax_eq⟩ :=
          Finset.exists_mem_eq_sup R₀ hR0e (fun r => (G'.image (proj r)).card)
        change R₀.sup (fun r => (G'.image (proj r)).card) * V.card ≤ _
        rw [hmax_eq]
        exact hG'_proj r hr
      · rw [Finset.not_nonempty_iff_eq_empty] at hR0e
        simp [maxProj, hR0e]
    have hreal : ((maxProj R₀ G' * V.card : ℕ) : ℝ) ≤ ((2 ^ R₀.card * (N * N) * F.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  have hVreal : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
  have hmaxG'_div : (maxProj R₀ G' : ℝ) ≤
      (2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) / (V.card : ℝ) := by
    rw [le_div_iff₀ hVreal]; exact hmaxG'
  have hSD_G' := hSD.2.2 G' hG'snd
  rw [hG'card] at hSD_G'
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hν'ne.mono hF'subF)
  have hF_le_2F' : (F.card : ℝ) ≤ (2 : ℝ) ^ R₀.card * (F'.card : ℝ) := by
    exact_mod_cast hν_card
  have hcomb1 : (F.card : ℝ) ≤
      (2 : ℝ) ^ R₀.card * C₀ * ((2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) / (V.card : ℝ)) ^ β := by
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hmaxG'_div hβpos.le
    calc
      (F.card : ℝ) ≤ (2 : ℝ) ^ R₀.card * (F'.card : ℝ) := hF_le_2F'
      _ ≤ (2 : ℝ) ^ R₀.card * (C₀ * (maxProj R₀ G' : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left hSD_G' (by positivity)
      _ ≤ (2 : ℝ) ^ R₀.card * (C₀ * ((2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) / (V.card : ℝ)) ^ β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0pos.le) (by positivity)
      _ = (2 : ℝ) ^ R₀.card * C₀ * ((2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) / (V.card : ℝ)) ^ β := by
            ring
  -- Simplify powers in hcomb1 to bound V.card ^ β
  have h2pow_eq : (2 : ℝ) ^ R₀.card * ((2 : ℝ) ^ R₀.card) ^ β = (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) := by
    rw [← Real.rpow_natCast (2 : ℝ) R₀.card, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hVbeta : (V.card : ℝ) ^ β ≤ C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (N : ℝ) ^ (3 * β - 1) := by
    have hnum_nn : 0 ≤ (2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ) := by positivity
    rw [Real.div_rpow hnum_nn hVreal.le] at hcomb1
    have hVβpos : 0 < (V.card : ℝ) ^ β := Real.rpow_pos_of_pos hVreal β
    have hm1 : (F.card : ℝ) * (V.card : ℝ) ^ β ≤
        (2 : ℝ) ^ R₀.card * C₀ * ((2 : ℝ) ^ R₀.card * (N : ℝ) ^ 2 * (F.card : ℝ)) ^ β := by
      have := mul_le_mul_of_nonneg_right hcomb1 hVβpos.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hVβpos.ne'] at this
      exact this
    rw [Real.mul_rpow (by positivity) hF_pos.le,
        Real.mul_rpow (by positivity) (sq_nonneg (N : ℝ))] at hm1
    have hFsplit : (F.card : ℝ) ^ β = (F.card : ℝ) * (F.card : ℝ) ^ (β - 1) := by
      rw [← Real.rpow_one_add' hF_pos.le (by linarith : (1 : ℝ) + (β - 1) ≠ 0)]
      ring_nf
    rw [hFsplit] at hm1
    have hcancel : (V.card : ℝ) ^ β ≤
        C₀ * ((2 : ℝ) ^ R₀.card * ((2 : ℝ) ^ R₀.card) ^ β) * ((N : ℝ) ^ 2) ^ β * (F.card : ℝ) ^ (β - 1) := by
      have hm1' : (F.card : ℝ) * (V.card : ℝ) ^ β ≤
          (F.card : ℝ) * (C₀ * ((2 : ℝ) ^ R₀.card * ((2 : ℝ) ^ R₀.card) ^ β) * ((N : ℝ) ^ 2) ^ β * (F.card : ℝ) ^ (β - 1)) := by
        linarith
      exact le_of_mul_le_mul_left hm1' hF_pos
    rw [h2pow_eq] at hcancel
    have hFN : (F.card : ℝ) ^ (β - 1) ≤ (N : ℝ) ^ (β - 1) :=
      Real.rpow_le_rpow hF_pos.le (by exact_mod_cast hF_le_N) (by linarith)
    have hNcomb : ((N : ℝ) ^ 2) ^ β * (N : ℝ) ^ (β - 1) = (N : ℝ) ^ (3 * β - 1) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNreal.le, ← Real.rpow_add hNreal]
      congr 1; push_cast; ring
    calc
      (V.card : ℝ) ^ β
          ≤ C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * ((N : ℝ) ^ 2) ^ β * (F.card : ℝ) ^ (β - 1) := hcancel
      _ ≤ C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * ((N : ℝ) ^ 2) ^ β * (N : ℝ) ^ (β - 1) :=
            mul_le_mul_of_nonneg_left hFN (by positivity)
      _ = C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (((N : ℝ) ^ 2) ^ β * (N : ℝ) ^ (β - 1)) := by ring
      _ = C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (N : ℝ) ^ (3 * β - 1) := by rw [hNcomb]
  -- Step 6: Combine G.card ^ (2 * β) ≤ N ^ β * V.card ^ β with hVbeta!
  have hG2β : (G.card : ℝ) ^ (2 * β) ≤
      C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (N : ℝ) ^ (4 * β - 1) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg (G.card : ℝ)) hV_cs hβpos.le
    rw [← Real.rpow_natCast (G.card : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg G.card),
        Real.mul_rpow hNreal.le hVreal.le] at h1
    have h2 : (2 : ℕ) * β = 2 * β := by norm_num
    rw [h2] at h1
    have hNmerge : (N : ℝ) ^ β * (N : ℝ) ^ (3 * β - 1) = (N : ℝ) ^ (4 * β - 1) := by
      rw [← Real.rpow_add hNreal]; congr 1; ring
    calc
      (G.card : ℝ) ^ (2 * β) ≤ (N : ℝ) ^ β * (V.card : ℝ) ^ β := h1
      _ ≤ (N : ℝ) ^ β * (C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (N : ℝ) ^ (3 * β - 1)) :=
            mul_le_mul_of_nonneg_left hVbeta (Real.rpow_nonneg hNreal.le _)
      _ = C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * ((N : ℝ) ^ β * (N : ℝ) ^ (3 * β - 1)) := by ring
      _ = C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (β + 1)) * (N : ℝ) ^ (4 * β - 1) := by rw [hNmerge]
  -- Raise both sides to 1 / (2 * β)
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg G.card) _) hG2β (by positivity : (0 : ℝ) ≤ 1 / (2 * β))
  rw [← Real.rpow_mul (Nat.cast_nonneg G.card),
      mul_one_div_cancel h2βpos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hNreal.le _),
      ← Real.rpow_mul hNreal.le] at hfinal
  have hexp : (4 * β - 1) * (1 / (2 * β)) = (4 * β - 1) / (2 * β) := by ring
  rw [hexp] at hfinal
  exact hfinal

/- ### Part 5: Explicit `O(n^{5/12})` Bound and Iterated `O_ε(n^{√2 - 1 + ε})` Theorem -/

/-- Explicit 4-slope step (`k = 1`, `β = 7/4`, `R₁ = {-3, -1, 0, 1}`). -/
theorem hasSD_step1 :
    HasSD ({-3, -1, 0, 1} : Finset ℚ) (7 / 4 : ℝ) ((2 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h := hasSD_step hasSD_base (r0 := -3) (rstar := -1) (s := 1)
    (by simp; norm_num) (by simp; norm_num) (by norm_num) (by norm_num)
  have hd0 : dualSlope (-3) (-1) 1 0 = 0 := by norm_num [dualSlope]
  have hd1 : dualSlope (-3) (-1) 1 1 = -1 := by norm_num [dualSlope]
  have hR : ({0, 1} : Finset ℚ) ∪ {-3, -1} ∪ ({0, 1} : Finset ℚ).image (dualSlope (-3) (-1) 1) =
      ({-3, -1, 0, 1} : Finset ℚ) := by
    ext x
    simp [hd0, hd1]
    tauto
  have hβ : (4 * (2 : ℝ) - 1) / (2 * 2) = 7 / 4 := by norm_num
  have hC : ((1 : ℝ) * (2 : ℝ) ^ ((({0, 1} : Finset ℚ).card : ℝ) * ((2 : ℝ) + 1))) ^ (1 / (2 * (2 : ℝ))) =
      (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hcard : ({0, 1} : Finset ℚ).card = 2 := Finset.card_pair (by norm_num)
    rw [hcard, one_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  rw [hR, hβ, hC] at h
  exact h

/-- Explicit 8-slope step (`k = 2`, `β = 12/7`, `R₂ = {-9, -5, -3, -2, -1, 0, 1, 3}`). -/
theorem hasSD_step2 :
    HasSD ({-9, -5, -3, -2, -1, 0, 1, 3} : Finset ℚ) (12 / 7 : ℝ) ((2 : ℝ) ^ ((25 : ℝ) / 7)) := by
  have h := hasSD_step hasSD_step1 (r0 := -5) (rstar := -2) (s := 2⁻¹)
    (by simp; norm_num) (by simp; norm_num) (by norm_num) (by norm_num)
  have hd1 : dualSlope (-5) (-2) 2⁻¹ (-3) = -9 := by norm_num [dualSlope]
  have hd2 : dualSlope (-5) (-2) 2⁻¹ (-1) = 3 := by norm_num [dualSlope]
  have hd3 : dualSlope (-5) (-2) 2⁻¹ 0 = 0 := by norm_num [dualSlope]
  have hd4 : dualSlope (-5) (-2) 2⁻¹ 1 = -1 := by norm_num [dualSlope]
  have hR : ({-3, -1, 0, 1} : Finset ℚ) ∪ {-5, -2} ∪
      ({-3, -1, 0, 1} : Finset ℚ).image (dualSlope (-5) (-2) 2⁻¹) =
      ({-9, -5, -3, -2, -1, 0, 1, 3} : Finset ℚ) := by
    ext x
    simp [hd1, hd2, hd3, hd4]
    tauto
  have hβ : (4 * (7 / 4 : ℝ) - 1) / (2 * (7 / 4)) = 12 / 7 := by norm_num
  have hC : (((2 : ℝ) ^ ((3 : ℝ) / 2)) *
      (2 : ℝ) ^ ((({-3, -1, 0, 1} : Finset ℚ).card : ℝ) * ((7 / 4 : ℝ) + 1))) ^
      (1 / (2 * (7 / 4 : ℝ))) = (2 : ℝ) ^ ((25 : ℝ) / 7) := by
    have hcard : ({-3, -1, 0, 1} : Finset ℚ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; norm_num),
          Finset.card_insert_of_notMem (by simp; norm_num),
          Finset.card_pair (by norm_num)]
    rw [hcard, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  rw [hR, hβ, hC] at h
  exact h

/-- Explicit all-`n` non-asymptotic upper bound strictly beating `O(n^{3/7})`:
    `Erdos709.f n ≤ 13 * ⌈2^(25/12) * n^(5/12)⌉` for every `n ≥ 1`. -/
theorem erdos_709_five_twelfths {n : ℕ} (hn : 1 ≤ n) :
    Erdos709.f n ≤
      ((Nat.ceil ((2 : ℝ) ^ ((25 : ℝ) / 12) * (n : ℝ) ^ ((5 : ℝ) / 12)) * 13 : ℕ) : ℝ) := by
  let R₂ : Finset ℚ := {-9, -5, -3, -2, -1, 0, 1, 3}
  have hR₂ : R₂.Nonempty := ⟨0, by simp [R₂]⟩
  have hden : commonDen R₂ = 1 := by
    unfold commonDen
    apply Finset.prod_eq_one
    intro r hr
    simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hsc : ∀ r ∈ R₂, scaledInt R₂ r = r.num := by
    intro r hr
    unfold scaledInt
    have hrd : r.den = 1 := by
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hden, hrd]
    norm_num
  have hsup : R₂.sup' hR₂ (scaledInt R₂) = 3 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro r hr
      rw [hsc r hr]
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; try norm_num)
    · have h3 : (3 : ℚ) ∈ R₂ := by simp [R₂]
      calc (3 : ℤ) = scaledInt R₂ 3 := by rw [hsc 3 h3]; simp
        _ ≤ R₂.sup' hR₂ (scaledInt R₂) := Finset.le_sup' (scaledInt R₂) h3
  have hinf : R₂.inf' hR₂ (scaledInt R₂) = -9 := by
    apply le_antisymm
    · have h9 : (-9 : ℚ) ∈ R₂ := by simp [R₂]
      calc R₂.inf' hR₂ (scaledInt R₂) ≤ scaledInt R₂ (-9) := Finset.inf'_le (scaledInt R₂) h9
        _ = (-9 : ℤ) := by rw [hsc (-9) h9]; simp
    · apply Finset.le_inf'
      intro r hr
      rw [hsc r hr]
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; try norm_num)
  have hspan : slopeSpan R₂ hR₂ = 13 := by
    unfold slopeSpan
    rw [hsup, hinf]
    norm_num
    rfl
  have hle := erdos_709_f_le_of_SD hR₂ hasSD_step2 hn
  rw [hspan] at hle
  have hCpow : ((2 : ℝ) ^ ((25 : ℝ) / 7)) ^ (1 / (12 / 7 : ℝ)) = (2 : ℝ) ^ ((25 : ℝ) / 12) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  have hexp : (1 : ℝ) - 1 / (12 / 7 : ℝ) = 5 / 12 := by norm_num
  rw [hCpow, hexp] at hle
  exact hle

/-- Asymptotic `O(n^{5/12})` theorem for `Erdos709.f`. -/
theorem erdos_709_isBigO_five_twelfths :
    Erdos709.f =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 12)) := by
  have hR₂ : ({-9, -5, -3, -2, -1, 0, 1, 3} : Finset ℚ).Nonempty := ⟨0, by simp⟩
  have h := erdos_709_isBigO_of_SD hR₂ hasSD_step2
  have hexp : (1 : ℝ) - 1 / (12 / 7 : ℝ) = 5 / 12 := by norm_num
  rw [hexp] at h
  exact h

/-- The Katz–Tao Corollary 3.5 exponent sequence `β₀ = 2`, `β_{k+1} = (4β_k - 1)/(2β_k)`. -/
noncomputable def betaSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 => (4 * betaSeq k - 1) / (2 * betaSeq k)

lemma betaSeq_gt_limit (k : ℕ) : 1 + Real.sqrt 2 / 2 < betaSeq k := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 2 < 2 := by nlinarith
  induction k with
  | zero =>
    unfold betaSeq
    linarith
  | succ k ih =>
    unfold betaSeq
    have hbpos : 0 < betaSeq k := by linarith
    rw [lt_div_iff₀ (by linarith : 0 < 2 * betaSeq k)]
    nlinarith

lemma betaSeq_gap (k : ℕ) :
    betaSeq k - (1 + Real.sqrt 2 / 2) ≤ (1 / 2 : ℝ) ^ k := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_gt1 : 1 < Real.sqrt 2 := by nlinarith
  induction k with
  | zero =>
    unfold betaSeq
    simp; linarith
  | succ k ih =>
    unfold betaSeq
    have hgt := betaSeq_gt_limit k
    have hbpos : 0 < betaSeq k := by linarith
    have hid : (4 * betaSeq k - 1) / (2 * betaSeq k) - (1 + Real.sqrt 2 / 2) =
        ((2 - Real.sqrt 2) / (2 * betaSeq k)) * (betaSeq k - (1 + Real.sqrt 2 / 2)) := by
      field_simp [hbpos.ne']
      nlinarith
    rw [hid, pow_succ']
    have hfac_le : (2 - Real.sqrt 2) / (2 * betaSeq k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hgap_nn : 0 ≤ betaSeq k - (1 + Real.sqrt 2 / 2) := by linarith
    calc
      (2 - Real.sqrt 2) / (2 * betaSeq k) * (betaSeq k - (1 + Real.sqrt 2 / 2))
          ≤ (1 / 2) * (betaSeq k - (1 + Real.sqrt 2 / 2)) :=
            mul_le_mul_of_nonneg_right hfac_le hgap_nn
      _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)

/-- Every iterate `betaSeq k` is realized by a finite rational slope set `R_k` and constant `C_k`. -/
theorem exists_hasSD_betaSeq (k : ℕ) :
    ∃ (R : Finset ℚ) (C : ℝ), R.Nonempty ∧ HasSD R (betaSeq k) C := by
  induction k with
  | zero =>
    exact ⟨{0, 1}, 1, ⟨0, by simp⟩, hasSD_base⟩
  | succ k ih =>
    rcases ih with ⟨R₀, C₀, hR₀, hSD₀⟩
    let M : ℚ := R₀.sup' hR₀ id
    let r0 : ℚ := M + 1
    let rstar : ℚ := M + 2
    have hr0 : r0 ∉ R₀ := by
      intro hmem
      have hle : r0 ≤ M := Finset.le_sup' id hmem
      dsimp [r0] at hle; linarith
    have hrs : rstar ∉ R₀ := by
      intro hmem
      have hle : rstar ≤ M := Finset.le_sup' id hmem
      dsimp [rstar] at hle; linarith
    have h0s : r0 ≠ rstar := by dsimp [r0, rstar]; linarith
    have hs : (1 : ℚ) ≠ 0 := by norm_num
    refine ⟨R₀ ∪ {r0, rstar} ∪ R₀.image (dualSlope r0 rstar 1),
      (C₀ * (2 : ℝ) ^ ((R₀.card : ℝ) * (betaSeq k + 1))) ^ (1 / (2 * betaSeq k)),
      ?_, ?_⟩
    · exact ⟨r0, by simp⟩
    · exact hasSD_step hSD₀ hr0 hrs h0s hs

/-- Main iterated asymptotic theorem: for every `ε > 0`,
    `Erdos709.f =O[atTop] (fun n => n^(√2 - 1 + ε))` (`√2 - 1 ≈ 0.41421 < 3/7 ≈ 0.42857`). -/
theorem erdos_709_sqrt2_minus_one {ε : ℝ} (hε : 0 < ε) :
    Erdos709.f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.sqrt 2 - 1 + ε)) := by
  -- Pick k large enough that (1/2)^k < ε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨R, C, hR, hSD⟩ := exists_hasSD_betaSeq k
  have hO := erdos_709_isBigO_of_SD hR hSD
  -- Show 1 - 1 / betaSeq k ≤ Real.sqrt 2 - 1 + ε
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlim_pos : 0 < 1 + Real.sqrt 2 / 2 := by linarith
  have hgt := betaSeq_gt_limit k
  have hbpos : 0 < betaSeq k := by linarith
  have hgap := betaSeq_gap k
  have hinv_id : 1 - 1 / (1 + Real.sqrt 2 / 2) = Real.sqrt 2 - 1 := by
    field_simp [hlim_pos.ne']
    nlinarith
  have hexp_le : 1 - 1 / betaSeq k ≤ Real.sqrt 2 - 1 + ε := by
    have hdiff : (1 - 1 / betaSeq k) - (1 - 1 / (1 + Real.sqrt 2 / 2)) =
        (betaSeq k - (1 + Real.sqrt 2 / 2)) / (betaSeq k * (1 + Real.sqrt 2 / 2)) := by
      field_simp [hbpos.ne', hlim_pos.ne']
      ring
    rw [hinv_id] at hdiff
    have hden_ge1 : 1 ≤ betaSeq k * (1 + Real.sqrt 2 / 2) := by nlinarith
    have hfrac_le : (betaSeq k - (1 + Real.sqrt 2 / 2)) / (betaSeq k * (1 + Real.sqrt 2 / 2)) ≤
        betaSeq k - (1 + Real.sqrt 2 / 2) :=
      div_le_self (by linarith) hden_ge1
    linarith
  refine hO.trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hexp_le

/-- Combined headline theorem bundling the explicit `5/12` all-`n` bound, the asymptotic
    `O(n^{5/12})` bound, and the iterated `O_ε(n^{√2 - 1 + ε})` bound for single-pass
    kernel axiom auditing across all headline results. -/
theorem erdos_709_all_headline :
    (∀ {n : ℕ}, 1 ≤ n →
      Erdos709.f n ≤
        ((Nat.ceil ((2 : ℝ) ^ ((25 : ℝ) / 12) * (n : ℝ) ^ ((5 : ℝ) / 12)) * 13 : ℕ) : ℝ)) ∧
    (Erdos709.f =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 12))) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Erdos709.f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (Real.sqrt 2 - 1 + ε))) :=
  ⟨fun hn => erdos_709_five_twelfths hn, erdos_709_isBigO_five_twelfths,
    fun hε => erdos_709_sqrt2_minus_one hε⟩

end Erdos709Upper
