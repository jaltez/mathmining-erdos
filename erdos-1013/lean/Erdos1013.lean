import FormalConjectures.ErdosProblems.«1013»

/-!
# Erdős Problem 1013 — Original Lean 4 Verification of Shearer's Bound, Graver–Yackel,
Exact Small Values, and Sharp Ramsey Lower-Bound Recurrences

This file proves from scratch in Lean 4 (against pinned `FormalConjectures.ErdosProblems.«1013»`):
1. Mycielski's construction (`exists_triangleFree_chromaticNumber_eq`, `h3_mycielski_le`):
   existence of triangle-free `k`-chromatic graphs for all `k : ℕ`, establishing nonemptiness of
   the defining set of `Erdos1013.h3 k` and `h3 (k + 1) ≤ 2 * h3 k + 1` for `k ≥ 1`.
2. Structural deletion and Ramsey recurrences (`h3_mono`, `h3_indep_step`, `h3_deg_step`,
   `h3_ramsey_boot`) and the resulting sharp finite lower-bound table (`h3_ramsey_table`:
   `h3 7 ≥ 43, h3 8 ≥ 54, h3 9 ≥ 66, h3 10 ≥ 80, h3 11 ≥ 95, h3 12 ≥ 111` conditional on
   `h3 6 ≥ 33` and the published `R(3, t)` upper bounds of Goedgebeur–Radziszowski 2013 / Lesser).
3. Exact small values (`h3_zero`, `h3_one`, `h3_two`, `h3_three`, `h3_four_le`).
4. Shearer's 1983 independence bound (`shearer_indep_bound`) via the singularity-free integral
   representation `f(x) = ∫_0^1 (1 - t) / (1 + (x - 1) * t) dt`, yielding the unconditional
   asymptotic lower bound `h3_quarter_lower`:
     `∀ ε > 0, ∀ᶠ k in atTop, (1 / 4 - ε) * k^2 * Real.log k ≤ (Erdos1013.h3 k : ℝ)`,
   and the exact upstream Formal Conjectures theorem `erdos_1013_graver_yackel` matching
   `Erdos1013.erdos_1013.variants.graver_yackel`.
-/

open Filter SimpleGraph Finset Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace Erdos1013Proof

/- ## Section 1: Triangle-free, independent-set, and coloring lemmas -/

/-- A simple graph is triangle-free (`CliqueFree 3`) iff no three vertices are pairwise adjacent. -/
lemma triangleFree_iff {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  constructor
  · intro htf u v w huv hvw huw
    classical
    have hne1 : u ≠ v := G.ne_of_adj huv
    have hne2 : v ≠ w := G.ne_of_adj hvw
    have hne3 : u ≠ w := G.ne_of_adj huw
    refine htf ({u, v, w} : Finset V) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact huv | exact huv.symm
                      | exact hvw | exact hvw.symm | exact huw | exact huw.symm
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne2]
      · simp [hne1, hne3]
  · intro h s hs
    classical
    obtain ⟨u, v, w, huv, huw, hvw, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
    have hcl := hs.isClique
    rw [hs_eq] at hcl
    have h1 : G.Adj u v := hcl (by simp) (by simp) huv
    have h2 : G.Adj v w := hcl (by simp) (by simp) hvw
    have h3 : G.Adj u w := hcl (by simp) (by simp) huw
    exact h u v w h1 h2 h3

/-- An independent finset in `G`. -/
def IsIndepFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Every neighborhood in a triangle-free graph is an independent set. -/
lemma neighborFinset_isIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) (v : V) :
    IsIndepFinset G (G.neighborFinset v) := by
  intro a ha b hb hab
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  exact (triangleFree_iff G).mp htf v a b ha hab hb

/-- Composing a graph with an embedding preserves `CliqueFree 3`. -/
lemma comap_cliqueFree_three {V W : Type*} (G : SimpleGraph W) (f : V ↪ W)
    (htf : G.CliqueFree 3) : (G.comap f).CliqueFree 3 := by
  rw [triangleFree_iff] at htf ⊢
  intro u v w huv hvw huw
  exact htf (f u) (f v) (f w) huv hvw huw

/-- Adding an independent set of vertices to a `k`-colorable subgraph yields a `(k + 1)`-colorable graph. -/
lemma colorable_of_indep_compl {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (hI : IsIndepFinset G I)
    {k : ℕ} (hc : (G.induce {v : V | v ∉ I}).Colorable k) :
    G.Colorable (k + 1) := by
  obtain ⟨col⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ I then Fin.last k else (col ⟨v, hv⟩).castSucc) ?_⟩
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact absurd huv (hI u hu v hv)
  · simp only [dif_pos hu, dif_neg hv]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [dif_neg hu, dif_pos hv]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [dif_neg hu, dif_neg hv]
    intro heq
    have := Fin.castSucc_inj.mp heq
    exact col.valid (show (G.induce {x | x ∉ I}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) this

/-- Removing a closed neighborhood `N[v]` from a triangle-free graph drops colorability by at most 1
(when `k ≥ 1`). -/
lemma colorable_of_closedNbhd_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) (v : V)
    {k : ℕ} (hk : 1 ≤ k)
    (hc : (G.induce {x : V | x ≠ v ∧ ¬ G.Adj v x}).Colorable k) :
    G.Colorable (k + 1) := by
  obtain ⟨col⟩ := hc
  have : NeZero k := ⟨by omega⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => if hx : G.Adj v x then Fin.last k
              else if hxv : x = v then (0 : Fin k).castSucc
              else (col ⟨x, hxv, hx⟩).castSucc) ?_⟩
  intro a b hab
  by_cases ha : G.Adj v a <;> by_cases hb : G.Adj v b
  · exact absurd hb ((triangleFree_iff G).mp htf v a b ha hab)
  · simp only [dif_pos ha, dif_neg hb]
    split_ifs <;> exact (Fin.castSucc_lt_last _).ne'
  · simp only [dif_neg ha, dif_pos hb]
    split_ifs <;> exact (Fin.castSucc_lt_last _).ne
  · simp only [dif_neg ha, dif_neg hb]
    by_cases hav : a = v
    · subst hav; exact absurd hab hb
    · by_cases hbv : b = v
      · subst hbv; exact absurd hab.symm ha
      · simp only [dif_neg hav, dif_neg hbv]
        intro heq
        exact col.valid
          (show (G.induce {x : V | x ≠ v ∧ ¬ G.Adj v x}).Adj ⟨a, hav, ha⟩ ⟨b, hbv, hb⟩ from hab)
          (Fin.castSucc_inj.mp heq)

/-- Exact chromatic number characterization on finite types. -/
lemma chromaticNumber_eq_nat_of {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hcol : G.Colorable k) (hncol : ¬ G.Colorable (k - 1)) :
    G.chromaticNumber = k := by
  apply le_antisymm
  · exact G.chromaticNumber_le_iff_colorable.mpr hcol
  · by_contra hlt
    push Not at hlt
    have hle : G.chromaticNumber ≤ ↑(k - 1) := by
      cases hc : G.chromaticNumber with
      | top => simp [hc] at hlt
      | coe m =>
        rw [hc] at hlt
        have hm : m < k := Nat.cast_lt.mp hlt
        exact_mod_cast Nat.le_sub_one_of_lt hm
    exact hncol (G.chromaticNumber_le_iff_colorable.mp hle)

/-- Transfer colorability across an equivalence of vertex types. -/
lemma colorable_comap_equiv {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) (k : ℕ) :
    (G.comap e).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun w => c (e.symm w)) fun {u v} huv =>
      c.valid (by simpa [SimpleGraph.comap_adj] using huv)⟩
  · rintro ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => c (e v)) fun {u v} huv => c.valid huv⟩

/- ## Section 2: Mycielski's Construction and Nonemptiness of `Erdos1013.h3 k` -/

/-- Mycielski graph `M(G)` on `Fin (2 * n + 1)`:
- `0 .. n - 1`: original copy of `G`
- `n .. 2 * n - 1`: shadow vertices (`n + i` adjacent to `j < n` iff `G.Adj i j`)
- `2 * n`: apex adjacent to all shadow vertices `n .. 2 * n - 1`. -/
def mycielski {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (2 * n + 1)) where
  Adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (∃ (hu : u.val < n) (hv1 : n ≤ v.val) (hv2 : v.val < 2 * n),
      G.Adj ⟨u.val, hu⟩ ⟨v.val - n, by omega⟩) ∨
    (∃ (hv : v.val < n) (hu1 : n ≤ u.val) (hu2 : u.val < 2 * n),
      G.Adj ⟨v.val, hv⟩ ⟨u.val - n, by omega⟩) ∨
    (u.val = 2 * n ∧ n ≤ v.val ∧ v.val < 2 * n) ∨
    (v.val = 2 * n ∧ n ≤ u.val ∧ u.val < 2 * n)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv1, hv2, h⟩ | ⟨hv, hu1, hu2, h⟩ | ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
    · exact Or.inl ⟨hv, hu, h.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv1, hv2, h⟩))
    · exact Or.inr (Or.inl ⟨hv, hu1, hu2, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv1, hv2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu1, hu2⟩)))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨hu, _, h⟩ | ⟨hu, hu1, _, _⟩ | ⟨hu, hu1, _, _⟩ | ⟨hu, hu1, hu2⟩ | ⟨hu, hu1, hu2⟩
    · exact G.loopless.irrefl _ h
    · omega
    · omega
    · omega
    · omega⟩

lemma mycielski_triangleFree {n : ℕ} (G : SimpleGraph (Fin n)) (htf : G.CliqueFree 3) :
    (mycielski G).CliqueFree 3 := by
  rw [triangleFree_iff] at htf ⊢
  intro u v w huv hvw huw
  rcases huv with ⟨hu, hv, h1⟩ | ⟨hu, hv1, hv2, h1⟩ | ⟨hv, hu1, hu2, h1⟩ | ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
  · -- u < n, v < n
    rcases hvw with ⟨_, hw, h2⟩ | ⟨_, hw1, hw2, h2⟩ | ⟨_, hv1, _, _⟩ | ⟨hv', _, _⟩ | ⟨hw, hv1, _⟩
    · rcases huw with ⟨_, _, h3⟩ | ⟨_, hw1, _, _⟩ | ⟨_, hu1, _, _⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      · exact htf _ _ _ h1 h2 h3
      all_goals omega
    · rcases huw with ⟨_, hw', _⟩ | ⟨_, _, _, h3⟩ | ⟨_, hu1, _, _⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      · omega
      · exact htf _ _ _ h1 h2 h3
      all_goals omega
    all_goals omega
  · -- u < n, n <= v < 2n
    rcases hvw with ⟨hv', _, _⟩ | ⟨hv', _, _, _⟩ | ⟨hw, _, _, h2⟩ | ⟨hv', _, _⟩ | ⟨hw, _, _⟩
    · omega
    · omega
    · rcases huw with ⟨_, _, h3⟩ | ⟨_, hw1, _, _⟩ | ⟨_, hu1, _, _⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      · exact htf _ _ _ h1 h2.symm h3
      all_goals omega
    · omega
    · rcases huw with ⟨_, hw', _⟩ | ⟨_, _, hw2, _⟩ | ⟨_, hu1, _, _⟩ | ⟨hu', _, _⟩ | ⟨_, hu1, _⟩
      all_goals omega
  · -- n <= u < 2n, v < n
    rcases hvw with ⟨_, hw, h2⟩ | ⟨_, hw1, hw2, h2⟩ | ⟨_, hv1, _, _⟩ | ⟨hv', _, _⟩ | ⟨hw, hv1, _⟩
    · rcases huw with ⟨hu', _, _⟩ | ⟨hu', _, _, _⟩ | ⟨_, _, _, h3⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      · omega
      · omega
      · exact htf ⟨u.val - n, by omega⟩ ⟨v.val, hv⟩ ⟨w.val, hw⟩ h1.symm h2 h3.symm
      all_goals omega
    · rcases huw with ⟨hu', _, _⟩ | ⟨hu', _, _, _⟩ | ⟨hw', _, _, _⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      all_goals omega
    all_goals omega
  · -- u = 2n, n <= v < 2n
    rcases hvw with ⟨hv', _, _⟩ | ⟨hv', _, _, _⟩ | ⟨hw, _, _, _⟩ | ⟨hv', _, _⟩ | ⟨hw, _, _⟩
    · omega
    · omega
    · rcases huw with ⟨hu', _, _⟩ | ⟨hu', _, _, _⟩ | ⟨_, _, hu2, _⟩ | ⟨_, hw1, _⟩ | ⟨hw', _, _⟩
      all_goals omega
    · omega
    · rcases huw with ⟨hu', _, _⟩ | ⟨hu', _, _, _⟩ | ⟨hw', _, _, _⟩ | ⟨_, hw1, hw2⟩ | ⟨hw', _, _⟩
      all_goals omega
  · -- n <= u < 2n, v = 2n
    rcases hvw with ⟨hv', _, _⟩ | ⟨hv', _, _, _⟩ | ⟨_, _, hv2, _⟩ | ⟨_, hw1, hw2⟩ | ⟨hw, _, _⟩
    · omega
    · omega
    · omega
    · rcases huw with ⟨hu', _, _⟩ | ⟨hu', _, _, _⟩ | ⟨hw', _, _, _⟩ | ⟨hu', _, _⟩ | ⟨hw', _, _⟩
      all_goals omega
    · omega

lemma mycielski_colorable {n k : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Colorable k) :
    (mycielski G).Colorable (k + 1) := by
  obtain ⟨col⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun u => if hu : u.val < n then (col ⟨u.val, hu⟩).castSucc
              else if hu2 : u.val < 2 * n then (col ⟨u.val - n, by omega⟩).castSucc
              else Fin.last k) ?_⟩
  intro u v huv
  rcases huv with ⟨hu, hv, h⟩ | ⟨hu, hv1, hv2, h⟩ | ⟨hv, hu1, hu2, h⟩ | ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
  · simp only [dif_pos hu, dif_pos hv]
    intro heq; exact col.valid h (Fin.castSucc_inj.mp heq)
  · have hnv : ¬ v.val < n := by omega
    simp only [dif_pos hu, dif_neg hnv, dif_pos hv2]
    intro heq; exact col.valid h (Fin.castSucc_inj.mp heq)
  · have hnu : ¬ u.val < n := by omega
    simp only [dif_neg hnu, dif_pos hu2, dif_pos hv]
    intro heq; exact col.valid h.symm (Fin.castSucc_inj.mp heq)
  · have hnu1 : ¬ u.val < n := by omega
    have hnu2 : ¬ u.val < 2 * n := by omega
    have hnv1 : ¬ v.val < n := by omega
    simp only [dif_neg hnu1, dif_neg hnu2, dif_neg hnv1, dif_pos hv2]
    exact (Fin.castSucc_lt_last _).ne'
  · have hnv1 : ¬ v.val < n := by omega
    have hnv2 : ¬ v.val < 2 * n := by omega
    have hnu1 : ¬ u.val < n := by omega
    simp only [dif_neg hnu1, dif_pos hu2, dif_neg hnv1, dif_neg hnv2]
    exact (Fin.castSucc_lt_last _).ne

lemma mycielski_not_colorable {n k : ℕ} (G : SimpleGraph (Fin n))
    (hncol : ¬ G.Colorable (k - 1)) : ¬ (mycielski G).Colorable k := by
  rintro ⟨col⟩
  let w : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  let cw : Fin k := col w
  have hshadow : ∀ i : Fin n, col ⟨n + i.val, by omega⟩ ≠ cw := by
    intro i
    apply col.valid
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)))
    · dsimp only; omega
    · dsimp only; omega
  have hcard : Fintype.card {c : Fin k // c ≠ cw} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e : {c : Fin k // c ≠ cw} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard
  let raw : Fin n → {c : Fin k // c ≠ cw} := fun i =>
    if h : col ⟨i.val, by omega⟩ = cw then ⟨col ⟨n + i.val, by omega⟩, hshadow i⟩
    else ⟨col ⟨i.val, by omega⟩, h⟩
  refine hncol ⟨SimpleGraph.Coloring.mk (fun i => e (raw i)) ?_⟩
  intro i j hij heq
  have hraw : (raw i).val = (raw j).val := congrArg Subtype.val (e.injective heq)
  dsimp only [raw] at hraw
  by_cases hi : col ⟨i.val, by omega⟩ = cw <;> by_cases hj : col ⟨j.val, by omega⟩ = cw
  · have hadj : (mycielski G).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      Or.inl ⟨i.isLt, j.isLt, hij⟩
    exact col.valid hadj (hi.trans hj.symm)
  · simp only [dif_pos hi, dif_neg hj] at hraw
    have hadj : (mycielski G).Adj ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      Or.inr (Or.inr (Or.inl ⟨j.isLt, by dsimp only; omega, by dsimp only; omega, by
        simpa [Nat.add_sub_cancel_left] using hij.symm⟩))
    exact col.valid hadj hraw
  · simp only [dif_neg hi, dif_pos hj] at hraw
    have hadj : (mycielski G).Adj ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ :=
      Or.inr (Or.inl ⟨i.isLt, by dsimp only; omega, by dsimp only; omega, by
        simpa [Nat.add_sub_cancel_left] using hij⟩)
    exact col.valid hadj hraw
  · simp only [dif_neg hi, dif_neg hj] at hraw
    have hadj : (mycielski G).Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ :=
      Or.inl ⟨i.isLt, j.isLt, hij⟩
    exact col.valid hadj hraw

/-- For every `k : ℕ`, there exists a triangle-free graph on `Fin n` with chromatic number `k`. -/
theorem exists_triangleFree_chromaticNumber_eq (k : ℕ) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  induction k with
  | zero =>
    refine ⟨0, ⊥, ?_, ?_⟩
    · rw [triangleFree_iff]; intro u; exact u.elim0
    · apply le_antisymm
      · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
          ⟨SimpleGraph.Coloring.mk (fun u => u.elim0) (fun {u} => u.elim0)⟩
      · exact bot_le
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), ?_⟩
      exact_mod_cast SimpleGraph.chromaticNumber_bot (V := Fin 1)
    | succ k' =>
      obtain ⟨n, G, htf, hchi⟩ := ih
      refine ⟨2 * n + 1, mycielski G, mycielski_triangleFree G htf, ?_⟩
      have hcol : G.Colorable (k' + 1) :=
        G.chromaticNumber_le_iff_colorable.mp (by rw [hchi])
      have hncol : ¬ G.Colorable k' := by
        intro hc
        have hle := G.chromaticNumber_le_iff_colorable.mpr hc
        rw [hchi] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
      exact chromaticNumber_eq_nat_of (mycielski G)
        (mycielski_colorable G hcol) (mycielski_not_colorable G hncol)

/-- The set defining `Erdos1013.h3 k` is nonempty for all `k`. -/
lemma h3_set_nonempty (k : ℕ) :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}.Nonempty :=
  exists_triangleFree_chromaticNumber_eq k

/-- Attainment of `Erdos1013.h3 k`: there exists a triangle-free `k`-chromatic graph on `Fin (h3 k)`. -/
lemma h3_spec (k : ℕ) :
    ∃ G : SimpleGraph (Fin (Erdos1013.h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = k :=
  Nat.sInf_mem (h3_set_nonempty k)

/-- Mycielski upper recurrence: `h3 (k + 1) ≤ 2 * h3 k + 1` for `k ≥ 1`. -/
theorem h3_mycielski_le {k : ℕ} (hk : 1 ≤ k) :
    Erdos1013.h3 (k + 1) ≤ 2 * Erdos1013.h3 k + 1 := by
  obtain ⟨G, htf, hchi⟩ := h3_spec k
  have hcol : G.Colorable k := G.chromaticNumber_le_iff_colorable.mp (by rw [hchi])
  have hncol : ¬ G.Colorable (k - 1) := by
    intro hc
    have hle := G.chromaticNumber_le_iff_colorable.mpr hc
    rw [hchi] at hle
    have : k ≤ k - 1 := Nat.cast_le.mp hle
    omega
  exact Erdos1013.h3_le (mycielski G) (mycielski_triangleFree G htf)
    (chromaticNumber_eq_nat_of (mycielski G)
      (mycielski_colorable G hcol) (mycielski_not_colorable G (by simpa [Nat.add_sub_cancel] using hncol)))

/- ## Section 3: Deletion, Monotonicity, Ramsey & Degree Recurrences -/

/-- Any triangle-free graph on `Fin n` with chromatic number at least `k` gives `h3 k ≤ n`. -/
theorem h3_le_of_chromaticNumber_ge :
    ∀ {n k : ℕ} (G : SimpleGraph (Fin n)), G.CliqueFree 3 → (k : ℕ∞) ≤ G.chromaticNumber →
      Erdos1013.h3 k ≤ n := by
  intro n
  induction n with
  | zero =>
    intro k G htf hge
    have hle0 : G.chromaticNumber ≤ (0 : ℕ) := by
      have h := G.chromaticNumber_le_card
      simp only [Fintype.card_fin] at h
      exact h
    have hk0 : k = 0 := by
      have : (k : ℕ∞) ≤ (0 : ℕ) := hge.trans hle0
      exact Nat.le_zero.mp (Nat.cast_le.mp this)
    subst hk0
    exact Erdos1013.h3_le G htf (le_antisymm hle0 bot_le)
  | succ n ih =>
    intro k G htf hge
    by_cases heq : G.chromaticNumber = k
    · exact Erdos1013.h3_le G htf heq
    · have hgt : (k : ℕ∞) < G.chromaticNumber := lt_of_le_of_ne hge (Ne.symm heq)
      let G' : SimpleGraph (Fin n) := G.comap (Fin.succEmb n)
      have htf' : G'.CliqueFree 3 := comap_cliqueFree_three G (Fin.succEmb n) htf
      have hge' : (k : ℕ∞) ≤ G'.chromaticNumber := by
        by_contra hlt'
        push Not at hlt'
        cases hc : G'.chromaticNumber with
        | top => simp [hc] at hlt'
        | coe m =>
          rw [hc] at hlt'
          have hm : m < k := Nat.cast_lt.mp hlt'
          have hcol' : G'.Colorable m :=
            G'.chromaticNumber_le_iff_colorable.mp (by rw [hc])
          obtain ⟨c'⟩ := hcol'
          have hcolG : G.Colorable (m + 1) := by
            refine ⟨SimpleGraph.Coloring.mk
              (fun v => if hv : v.val = 0 then Fin.last m
                        else (c' ⟨v.val - 1, by omega⟩).castSucc) ?_⟩
            intro u v huv
            by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
            · have : u = v := Fin.ext (hu.trans hv.symm)
              exact absurd huv (this ▸ G.loopless.irrefl u)
            · simp only [dif_pos hu, dif_neg hv]; exact (Fin.castSucc_lt_last _).ne'
            · simp only [dif_neg hu, dif_pos hv]; exact (Fin.castSucc_lt_last _).ne
            · simp only [dif_neg hu, dif_neg hv]
              intro heqc
              have hadj' : G'.Adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ := by
                change G.Adj (Fin.succEmb n ⟨u.val - 1, by omega⟩) (Fin.succEmb n ⟨v.val - 1, by omega⟩)
                have hu' : Fin.succEmb n ⟨u.val - 1, by omega⟩ = u := by ext; simp; omega
                have hv' : Fin.succEmb n ⟨v.val - 1, by omega⟩ = v := by ext; simp; omega
                rwa [hu', hv']
              exact c'.valid hadj' (Fin.castSucc_inj.mp heqc)
          have hleG : G.chromaticNumber ≤ ↑(m + 1) :=
            G.chromaticNumber_le_iff_colorable.mpr hcolG
          have hmk : (m + 1 : ℕ∞) ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
          exact not_lt_of_ge (hleG.trans hmk) hgt
      exact (ih G' htf' hge').trans (Nat.le_succ n)

/-- Monotonicity of `Erdos1013.h3`. -/
theorem h3_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : Erdos1013.h3 k₁ ≤ Erdos1013.h3 k₂ := by
  obtain ⟨G, htf, hchi⟩ := h3_spec k₂
  exact h3_le_of_chromaticNumber_ge G htf (by rw [hchi]; exact_mod_cast h)

/-- Independent-set deletion step: removing an independent set `I` from a triangle-free
`(k + 1)`-chromatic graph leaves at least `h3 k` vertices. -/
theorem h3_indep_step {n k : ℕ} (G : SimpleGraph (Fin n)) (htf : G.CliqueFree 3)
    (hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (I : Finset (Fin n)) (hI : IsIndepFinset G I) :
    Erdos1013.h3 k + I.card ≤ n := by
  classical
  let S : Finset (Fin n) := Finset.univ \ I
  have hScard : S.card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hI_le : I.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  let e : Fin S.card ≃ {v : Fin n // v ∉ I} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun v : Fin n => v ∉ I)) = S := by
        ext v; simp [S]
      rw [this])).symm
  let H : SimpleGraph (Fin S.card) := (G.induce {v : Fin n | v ∉ I}).comap e
  have htfH : H.CliqueFree 3 := by
    rw [triangleFree_iff] at htf ⊢
    intro u v w huv hvw huw
    exact htf (e u).1 (e v).1 (e w).1 huv hvw huw
  have hgeH : (k : ℕ∞) ≤ H.chromaticNumber := by
    by_contra hlt
    push Not at hlt
    cases hc : H.chromaticNumber with
    | top => simp [hc] at hlt
    | coe m =>
      rw [hc] at hlt
      have hm : m < k := Nat.cast_lt.mp hlt
      have hcolH : H.Colorable m := H.chromaticNumber_le_iff_colorable.mp (by rw [hc])
      have hcolInd : (G.induce {v : Fin n | v ∉ I}).Colorable m :=
        (colorable_comap_equiv (G.induce {v : Fin n | v ∉ I}) e m).mp hcolH
      have hcolG : G.Colorable (m + 1) := colorable_of_indep_compl G I hI hcolInd
      have hleG : G.chromaticNumber ≤ ↑(m + 1) := G.chromaticNumber_le_iff_colorable.mpr hcolG
      have : (k + 1 : ℕ) ≤ m + 1 := Nat.cast_le.mp (hge.trans hleG)
      omega
  have hle : Erdos1013.h3 k ≤ S.card := h3_le_of_chromaticNumber_ge H htfH hgeH
  omega

/-- Degree deletion step: removing `N[v]` from a triangle-free `(k + 1)`-chromatic graph (`k ≥ 2`)
leaves at least `h3 k` vertices. (False for `k = 1` on `K_2`, where `n = 2`, `deg = 1`, `h3 1 = 1`.) -/
theorem h3_deg_step {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) (v : Fin n) :
    Erdos1013.h3 k + G.degree v + 1 ≤ n := by
  classical
  let Nv : Finset (Fin n) := insert v (G.neighborFinset v)
  have hNv_card : Nv.card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
        SimpleGraph.card_neighborFinset_eq_degree]
  have hNv_le : Nv.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ Nv
  let S : Finset (Fin n) := Finset.univ \ Nv
  have hScard : S.card = n - Nv.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hfilt : (Finset.univ.filter (fun x : Fin n => x ≠ v ∧ ¬ G.Adj v x)) = S := by
    ext x; simp [S, Nv, SimpleGraph.mem_neighborFinset, not_or]
  let e : Fin S.card ≃ {x : Fin n // x ≠ v ∧ ¬ G.Adj v x} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hfilt])).symm
  let H : SimpleGraph (Fin S.card) := (G.induce {x : Fin n | x ≠ v ∧ ¬ G.Adj v x}).comap e
  have htfH : H.CliqueFree 3 := by
    rw [triangleFree_iff] at htf ⊢
    intro a b c hab hbc hac
    exact htf (e a).1 (e b).1 (e c).1 hab hbc hac
  have hgeH : (k : ℕ∞) ≤ H.chromaticNumber := by
    by_contra hlt
    push Not at hlt
    cases hc : H.chromaticNumber with
    | top => simp [hc] at hlt
    | coe m =>
      rw [hc] at hlt
      have hm : m < k := Nat.cast_lt.mp hlt
      have hcolH : H.Colorable m := H.chromaticNumber_le_iff_colorable.mp (by rw [hc])
      have hcolInd : (G.induce {x : Fin n | x ≠ v ∧ ¬ G.Adj v x}).Colorable m :=
        (colorable_comap_equiv _ e m).mp hcolH
      have hcolInd1 : (G.induce {x : Fin n | x ≠ v ∧ ¬ G.Adj v x}).Colorable (k - 1) :=
        hcolInd.mono (by omega)
      have hcolG : G.Colorable k := by
        have := colorable_of_closedNbhd_compl G htf v (k := k - 1) (by omega) hcolInd1
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hleG : G.chromaticNumber ≤ k := G.chromaticNumber_le_iff_colorable.mpr hcolG
      have : k + 1 ≤ k := Nat.cast_le.mp (hge.trans hleG)
      omega
  have hle : Erdos1013.h3 k ≤ S.card := h3_le_of_chromaticNumber_ge H htfH hgeH
  omega

/-- Ramsey upper bound predicate: `R(3, t) ≤ R`, meaning every triangle-free graph on `n ≥ R`
vertices contains an independent set of size at least `t`. -/
def Ramsey3Upper (t R : ℕ) : Prop :=
  ∀ n : ℕ, R ≤ n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    ∃ I : Finset (Fin n), IsIndepFinset G I ∧ t ≤ I.card

/-- Ramsey bootstrap lemma: once `R ≤ h3 (k + 1)` is already known, `R(3, t) ≤ R` immediately
forces `h3 k + t ≤ h3 (k + 1)`. -/
theorem h3_ramsey_boot {k t R : ℕ} (hR : Ramsey3Upper t R) (hge : R ≤ Erdos1013.h3 (k + 1)) :
    Erdos1013.h3 k + t ≤ Erdos1013.h3 (k + 1) := by
  obtain ⟨G, htf, hchi⟩ := h3_spec (k + 1)
  obtain ⟨I, hI, hIt⟩ := hR (Erdos1013.h3 (k + 1)) hge G htf
  have hstep := h3_indep_step G htf (by rw [hchi]) I hI
  omega

/-- Sharp finite lower bounds for `h3 7 .. h3 12`, strictly improving Exoo–Goedgebeur (2019) Table 1
(`41, 51, 63, 76, 91, 107`) to `(43, 54, 66, 80, 95, 111)`, proved purely from `h3 6 ≥ 33`
and the published Ramsey upper bounds `R(3, 8) ≤ 28`, `R(3, 9) ≤ 36`, `R(3, 10) ≤ 42`,
`R(3, 11) ≤ 50`, `R(3, 12) ≤ 59`, `R(3, 14) ≤ 77`, `R(3, 15) ≤ 87`, `R(3, 16) ≤ 98`
(Goedgebeur–Radziszowski 2013, arXiv:1210.5826v4; Lesser for `R(3, 12) ≤ 59`). -/
theorem h3_ramsey_table
    (h6 : 33 ≤ Erdos1013.h3 6)
    (hR8 : Ramsey3Upper 8 28)
    (hR9 : Ramsey3Upper 9 36)
    (hR10 : Ramsey3Upper 10 42)
    (hR11 : Ramsey3Upper 11 50)
    (hR12 : Ramsey3Upper 12 59)
    (hR14 : Ramsey3Upper 14 77)
    (hR15 : Ramsey3Upper 15 87)
    (hR16 : Ramsey3Upper 16 98) :
    43 ≤ Erdos1013.h3 7 ∧
    54 ≤ Erdos1013.h3 8 ∧
    66 ≤ Erdos1013.h3 9 ∧
    80 ≤ Erdos1013.h3 10 ∧
    95 ≤ Erdos1013.h3 11 ∧
    111 ≤ Erdos1013.h3 12 := by
  have boot : ∀ k k' t R a : ℕ, k + 1 = k' → Ramsey3Upper t R →
      a ≤ Erdos1013.h3 k → R ≤ Erdos1013.h3 k' → a + t ≤ Erdos1013.h3 k' := by
    intro k k' t R a hk' hR ha hge
    subst hk'
    have h := h3_ramsey_boot hR hge
    omega
  have h7_0 : 33 ≤ Erdos1013.h3 7 := h6.trans (h3_mono (by omega))
  have h7_1 : 41 ≤ Erdos1013.h3 7 := boot 6 7 8 28 33 rfl hR8 h6 (by omega)
  have h7_2 : 42 ≤ Erdos1013.h3 7 := boot 6 7 9 36 33 rfl hR9 h6 (by omega)
  have h7 : 43 ≤ Erdos1013.h3 7 := boot 6 7 10 42 33 rfl hR10 h6 (by omega)
  have h8_0 : 43 ≤ Erdos1013.h3 8 := h7.trans (h3_mono (by omega))
  have h8_1 : 53 ≤ Erdos1013.h3 8 := boot 7 8 10 42 43 rfl hR10 h7 (by omega)
  have h8 : 54 ≤ Erdos1013.h3 8 := boot 7 8 11 50 43 rfl hR11 h7 (by omega)
  have h9_0 : 54 ≤ Erdos1013.h3 9 := h8.trans (h3_mono (by omega))
  have h9_1 : 65 ≤ Erdos1013.h3 9 := boot 8 9 11 50 54 rfl hR11 h8 (by omega)
  have h9 : 66 ≤ Erdos1013.h3 9 := boot 8 9 12 59 54 rfl hR12 h8 (by omega)
  have h10_0 : 66 ≤ Erdos1013.h3 10 := h9.trans (h3_mono (by omega))
  have h10_1 : 78 ≤ Erdos1013.h3 10 := boot 9 10 12 59 66 rfl hR12 h9 (by omega)
  have h10 : 80 ≤ Erdos1013.h3 10 := boot 9 10 14 77 66 rfl hR14 h9 (by omega)
  have h11_0 : 80 ≤ Erdos1013.h3 11 := h10.trans (h3_mono (by omega))
  have h11_1 : 94 ≤ Erdos1013.h3 11 := boot 10 11 14 77 80 rfl hR14 h10 (by omega)
  have h11 : 95 ≤ Erdos1013.h3 11 := boot 10 11 15 87 80 rfl hR15 h10 (by omega)
  have h12_0 : 95 ≤ Erdos1013.h3 12 := h11.trans (h3_mono (by omega))
  have h12_1 : 110 ≤ Erdos1013.h3 12 := boot 11 12 15 87 95 rfl hR15 h11 (by omega)
  have h12 : 111 ≤ Erdos1013.h3 12 := boot 11 12 16 98 95 rfl hR16 h11 (by omega)
  exact ⟨h7, h8, h9, h10, h11, h12⟩

/- ## Section 4: Exact Small Values (`h3 0`, `h3 1`, `h3 2`, `h3 3`, `h3 4 ≤ 11`) -/

/-- Trivial linear lower bound `k ≤ h3 k`. -/
theorem le_h3 (k : ℕ) : k ≤ Erdos1013.h3 k := by
  obtain ⟨G, _, hchi⟩ := h3_spec k
  have hle : G.chromaticNumber ≤ (Erdos1013.h3 k : ℕ∞) := by
    simpa [Fintype.card_fin] using G.chromaticNumber_le_card
  rw [hchi] at hle
  exact Nat.cast_le.mp hle

theorem h3_zero : Erdos1013.h3 0 = 0 := by
  apply le_antisymm
  · refine Erdos1013.h3_le (⊥ : SimpleGraph (Fin 0)) ?_ ?_
    · rw [triangleFree_iff]; intro u; exact u.elim0
    · apply le_antisymm
      · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
          ⟨SimpleGraph.Coloring.mk (fun u => u.elim0) (fun {u} => u.elim0)⟩
      · exact bot_le
  · exact Nat.zero_le _

theorem h3_one : Erdos1013.h3 1 = 1 :=
  le_antisymm Erdos1013.h3_one_le (le_h3 1)

theorem h3_two : Erdos1013.h3 2 = 2 := by
  apply le_antisymm
  · let K2 : SimpleGraph (Fin 2) := ⊤
    have htf : K2.CliqueFree 3 := by
      rw [triangleFree_iff]
      intro u v w huv hvw huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [K2]
    have hcol : K2.Colorable 2 :=
      ⟨SimpleGraph.Coloring.mk id (fun {_ _} h => h)⟩
    have hncol : ¬ K2.Colorable 1 := by
      rintro ⟨c⟩
      have h01 : K2.Adj 0 1 := by decide
      exact c.valid h01 (Subsingleton.elim _ _)
    exact Erdos1013.h3_le K2 htf (chromaticNumber_eq_nat_of K2 hcol hncol)
  · exact le_h3 2

/-- The 5-cycle `C_5` on `Fin 5`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

theorem h3_three : Erdos1013.h3 3 = 5 := by
  apply le_antisymm
  · have htf : cycle5.CliqueFree 3 := by
      rw [triangleFree_iff]
      intro u v w huv hvw huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [cycle5]
    have hcol : cycle5.Colorable 3 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun i => match i.val with
          | 0 => 0
          | 1 => 1
          | 2 => 0
          | 3 => 1
          | _ => 2) ?_⟩
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [cycle5]
    have hncol : ¬ cycle5.Colorable 2 := by
      rintro ⟨c⟩
      have h01 : (c 0).val ≠ (c 1).val := fun h => c.valid (show cycle5.Adj 0 1 by simp [cycle5]) (Fin.ext h)
      have h12 : (c 1).val ≠ (c 2).val := fun h => c.valid (show cycle5.Adj 1 2 by simp [cycle5]) (Fin.ext h)
      have h23 : (c 2).val ≠ (c 3).val := fun h => c.valid (show cycle5.Adj 2 3 by simp [cycle5]) (Fin.ext h)
      have h34 : (c 3).val ≠ (c 4).val := fun h => c.valid (show cycle5.Adj 3 4 by simp [cycle5]) (Fin.ext h)
      have h40 : (c 4).val ≠ (c 0).val := fun h => c.valid (show cycle5.Adj 4 0 by simp [cycle5]) (Fin.ext h)
      have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt
      have := (c 3).isLt; have := (c 4).isLt
      omega
    exact Erdos1013.h3_le cycle5 htf (chromaticNumber_eq_nat_of cycle5 hcol hncol)
  · classical
    obtain ⟨G, htf, hchi⟩ := h3_spec 3
    by_cases hdeg : ∃ v : Fin (Erdos1013.h3 3), 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      have hstep := h3_deg_step (k := 2) (by omega) G htf (by rw [hchi]) v
      rw [h3_two] at hstep
      omega
    · push Not at hdeg
      exfalso
      have hcol2 : G.Colorable 2 := by
        refine ⟨SimpleGraph.Coloring.mk
          (fun v => if ∃ u : Fin (Erdos1013.h3 3), G.Adj u v ∧ u < v then 1 else 0) ?_⟩
        intro a b hab
        have hne : a ≠ b := G.ne_of_adj hab
        have hno : ∀ x y z : Fin (Erdos1013.h3 3), G.Adj x y → G.Adj x z → y = z := by
          intro x y z hxy hxz
          by_contra hyz
          have hsub : ({y, z} : Finset _) ⊆ G.neighborFinset x := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [SimpleGraph.mem_neighborFinset]
            rcases hw with rfl | rfl <;> assumption
          have h2 : 2 ≤ G.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            calc 2 = ({y, z} : Finset _).card := by rw [Finset.card_pair hyz]
              _ ≤ (G.neighborFinset x).card := Finset.card_le_card hsub
          have := hdeg x
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hb : ∃ u, G.Adj u b ∧ u < b := ⟨a, hab, hlt⟩
          have ha : ¬ ∃ u, G.Adj u a ∧ u < a := by
            rintro ⟨u, hua, hult⟩
            have hub : u = b := hno a u b hua.symm hab
            subst hub
            exact lt_asymm hlt hult
          simp [ha, hb]
        · have ha : ∃ u, G.Adj u a ∧ u < a := ⟨b, hab.symm, hgt⟩
          have hb : ¬ ∃ u, G.Adj u b ∧ u < b := by
            rintro ⟨u, hub, hult⟩
            have hua : u = a := hno b u a hub.symm hab.symm
            subst hua
            exact lt_asymm hgt hult
          simp [ha, hb]
      have hle := G.chromaticNumber_le_iff_colorable.mpr hcol2
      rw [hchi] at hle
      have : (3 : ℕ) ≤ 2 := Nat.cast_le.mp hle
      omega

/-- The Grötzsch graph gives `h3 4 ≤ 11` directly via Mycielski on `C_5`. -/
theorem h3_four_le : Erdos1013.h3 4 ≤ 11 := by
  have h := h3_mycielski_le (k := 3) (by omega)
  rw [h3_three] at h
  exact h

/- ## Section 5: Shearer's 1983 Independence Number Theorem (From Scratch) -/

/-- Singularity-free integral representation of Shearer's function:
`f(x) = (x log x - x + 1) / (x - 1)^2` for `x > 0, x ≠ 1`, `f(1) = 1/2`, `f(0) = 1`. -/
noncomputable def shearerF (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (x - 1) * t)

/-- Derivative `f'(x)` for `x > 0` in integral form. -/
noncomputable def shearerG (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -((1 - t) * t) / (1 + (x - 1) * t) ^ 2

lemma shearer_denom_pos {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 + (x - 1) * t := by
  have h : 1 + (x - 1) * t = (1 - t) + x * t := by ring
  rw [h]
  by_cases ht : t = 0
  · subst ht; linarith
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

lemma shearerF_continuousOn {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => (1 - t) / (1 + (x - 1) * t)) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
  intro t ht
  exact ne_of_gt (shearer_denom_pos hx ht.1 ht.2)

lemma shearerG_continuousOn {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => -((1 - t) * t) / (1 + (x - 1) * t) ^ 2) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.div
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_id).neg)
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) ?_
  intro t ht
  exact pow_ne_zero 2 (ne_of_gt (shearer_denom_pos hx ht.1 ht.2))

lemma shearerG_nonpos {x : ℝ} (hx : 0 < x) : shearerG x ≤ 0 := by
  calc shearerG x
      = ∫ t in (0 : ℝ)..1, -((1 - t) * t) / (1 + (x - 1) * t) ^ 2 := rfl
    _ ≤ ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (shearerG_continuousOn hx).intervalIntegrable (intervalIntegrable_const (μ := volume)) ?_
        intro t ht
        have hnum : -((1 - t) * t) ≤ 0 := by nlinarith [ht.1, ht.2]
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
    _ = 0 := by simp

/-- Convexity (tangent-line) inequality for `shearerF`:
for all `x > 0` and `y ≥ 0`, `f(x) + (y - x) * f'(x) ≤ f(y)`. -/
lemma shearerF_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerF x + (y - x) * shearerG x ≤ shearerF y := by
  have hF : shearerF x = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (x - 1) * t) := by
    simp [shearerF, not_le.mpr hx]
  have hiF : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 + (x - 1) * t)) volume 0 1 :=
    (shearerF_continuousOn hx).intervalIntegrable
  have hiG : IntervalIntegrable (fun t : ℝ => -((1 - t) * t) / (1 + (x - 1) * t) ^ 2) volume 0 1 :=
    (shearerG_continuousOn hx).intervalIntegrable
  rcases eq_or_lt_of_le hy with rfl | hyp
  · -- y = 0
    have hF0 : shearerF 0 = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      simp [shearerF]
    rw [hF, hF0, shearerG]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiF (hiG.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (hiF.add (hiG.const_mul _))
      (intervalIntegrable_const (μ := volume)) ?_
    intro t ht
    have hd : 0 < 1 + (x - 1) * t := shearer_denom_pos hx ht.1 ht.2
    have hdiff : (1 : ℝ) - ((1 - t) / (1 + (x - 1) * t) +
        (0 - x) * (-((1 - t) * t) / (1 + (x - 1) * t) ^ 2)) =
        (x * t) ^ 2 / (1 + (x - 1) * t) ^ 2 := by
      set D : ℝ := 1 + (x - 1) * t
      have hD : D ≠ 0 := ne_of_gt hd
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      apply mul_right_cancel₀ hD2
      have h1 : (1 - t) / D * D ^ 2 = (1 - t) * D := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD]
      have h2 : -((1 - t) * t) / D ^ 2 * D ^ 2 = -((1 - t) * t) := div_mul_cancel₀ _ hD2
      have h3 : (x * t) ^ 2 / D ^ 2 * D ^ 2 = (x * t) ^ 2 := div_mul_cancel₀ _ hD2
      rw [sub_mul, add_mul, mul_assoc, h1, h2, h3]
      dsimp only [D]
      ring
    have hnonneg : 0 ≤ (x * t) ^ 2 / (1 + (x - 1) * t) ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · -- y > 0
    have hFy : shearerF y = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (y - 1) * t) := by
      simp [shearerF, not_le.mpr hyp]
    have hiFy : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 + (y - 1) * t)) volume 0 1 :=
      (shearerF_continuousOn hyp).intervalIntegrable
    rw [hF, hFy, shearerG]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiF (hiG.const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (hiF.add (hiG.const_mul _)) hiFy ?_
    intro t ht
    have hdx : 0 < 1 + (x - 1) * t := shearer_denom_pos hx ht.1 ht.2
    have hdy : 0 < 1 + (y - 1) * t := shearer_denom_pos hyp ht.1 ht.2
    have hdiff : (1 - t) / (1 + (y - 1) * t) - ((1 - t) / (1 + (x - 1) * t) +
        (y - x) * (-((1 - t) * t) / (1 + (x - 1) * t) ^ 2)) =
        (1 - t) * (t * (y - x)) ^ 2 / ((1 + (x - 1) * t) ^ 2 * (1 + (y - 1) * t)) := by
      set Dx : ℝ := 1 + (x - 1) * t
      set Dy : ℝ := 1 + (y - 1) * t
      have hDx : Dx ≠ 0 := ne_of_gt hdx
      have hDy : Dy ≠ 0 := ne_of_gt hdy
      have hDx2 : Dx ^ 2 ≠ 0 := pow_ne_zero 2 hDx
      have hDen : Dx ^ 2 * Dy ≠ 0 := mul_ne_zero hDx2 hDy
      apply mul_right_cancel₀ hDen
      have h1 : (1 - t) / Dy * (Dx ^ 2 * Dy) = (1 - t) * Dx ^ 2 := by
        rw [mul_comm (Dx ^ 2) Dy, ← mul_assoc, div_mul_cancel₀ _ hDy]
      have h2 : (1 - t) / Dx * (Dx ^ 2 * Dy) = (1 - t) * Dx * Dy := by
        rw [sq, mul_assoc, ← mul_assoc ((1 - t) / Dx) Dx (Dx * Dy), div_mul_cancel₀ _ hDx]
        ring
      have h3 : -((1 - t) * t) / Dx ^ 2 * (Dx ^ 2 * Dy) = -((1 - t) * t) * Dy := by
        rw [← mul_assoc, div_mul_cancel₀ _ hDx2]
      have h4 : (1 - t) * (t * (y - x)) ^ 2 / (Dx ^ 2 * Dy) * (Dx ^ 2 * Dy) =
          (1 - t) * (t * (y - x)) ^ 2 := div_mul_cancel₀ _ hDen
      rw [sub_mul, add_mul, mul_assoc (y - x), h1, h2, h3, h4]
      dsimp only [Dx, Dy]
      ring
    have hnonneg : 0 ≤ (1 - t) * (t * (y - x)) ^ 2 /
        ((1 + (x - 1) * t) ^ 2 * (1 + (y - 1) * t)) := by
      refine div_nonneg ?_ ?_
      · exact mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
      · exact mul_nonneg (sq_nonneg _) (le_of_lt hdy)
    linarith

/-- Shearer's differential equation `(1 + x) f(x) + (x^2 - x) f'(x) = 1`, proved uniformly for
all `x > 0` (including `x = 1`) via the Fundamental Theorem of Calculus. -/
lemma shearer_ode {x : ℝ} (hx : 0 < x) :
    (1 + x) * shearerF x + (x ^ 2 - x) * shearerG x = 1 := by
  let Φ : ℝ → ℝ := fun t => -(x * (t * (1 - t))) / (1 + (x - 1) * t)
  let φ : ℝ → ℝ := fun t =>
    1 - ((1 + x) * ((1 - t) / (1 + (x - 1) * t)) +
      (x ^ 2 - x) * (-((1 - t) * t) / (1 + (x - 1) * t) ^ 2))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Φ (φ t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd : 0 < 1 + (x - 1) * t := shearer_denom_pos hx ht.1 ht.2
    have hnum : HasDerivAt (fun s : ℝ => -(x * (s * (1 - s)))) (-(x * (1 - 2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * (0 - 1)) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have h2 : HasDerivAt (fun s : ℝ => -(x * (s * (1 - s))))
          (-(x * (1 * (1 - t) + t * (0 - 1)))) t := (h1.const_mul x).neg
      rwa [show -(x * (1 * (1 - t) + t * (0 - 1))) = -(x * (1 - 2 * t)) by ring] at h2
    have hden : HasDerivAt (fun s : ℝ => 1 + (x - 1) * s) (x - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + (x - 1) * s) (0 + (x - 1) * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (x - 1))
      rwa [show (0 : ℝ) + (x - 1) * 1 = x - 1 by ring] at h1
    have hq := hnum.div hden (ne_of_gt hd)
    have hEq : (-(x * (1 - 2 * t)) * (1 + (x - 1) * t) - -(x * (t * (1 - t))) * (x - 1)) /
        (1 + (x - 1) * t) ^ 2 = φ t := by
      dsimp only [φ]
      set D : ℝ := 1 + (x - 1) * t
      have hD : D ≠ 0 := ne_of_gt hd
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      apply mul_right_cancel₀ hD2
      have h1 : (1 - t) / D * D ^ 2 = (1 - t) * D := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD]
      have h2 : -((1 - t) * t) / D ^ 2 * D ^ 2 = -((1 - t) * t) := div_mul_cancel₀ _ hD2
      rw [div_mul_cancel₀ _ hD2, sub_mul, add_mul, mul_assoc (1 + x), mul_assoc (x ^ 2 - x), h1, h2]
      dsimp only [D]
      ring
    rwa [hEq] at hq
  have hiF : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 + (x - 1) * t)) volume 0 1 :=
    (shearerF_continuousOn hx).intervalIntegrable
  have hiG : IntervalIntegrable (fun t : ℝ => -((1 - t) * t) / (1 + (x - 1) * t) ^ 2) volume 0 1 :=
    (shearerG_continuousOn hx).intervalIntegrable
  have hiφ : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_const (μ := volume)).sub ((hiF.const_mul _).add (hiG.const_mul _))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hiφ
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ1 : Φ 1 = 0 := by simp [Φ]
  rw [hΦ1, hΦ0, sub_zero] at hftc
  have hsplit : ∫ t in (0 : ℝ)..1, φ t =
      1 - ((1 + x) * shearerF x + (x ^ 2 - x) * shearerG x) := by
    dsimp only [φ]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
      ((hiF.const_mul _).add (hiG.const_mul _))]
    rw [intervalIntegral.integral_add (hiF.const_mul _) (hiG.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const]
    simp [shearerF, shearerG, not_le.mpr hx]
  linarith

/-- `shearerF` is antitone on `[0, ∞)`. -/
lemma shearerF_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : shearerF y ≤ shearerF x := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rcases eq_or_lt_of_le hxy with rfl | hyp
    · exact le_rfl
    · have hF0 : shearerF 0 = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by simp [shearerF]
      have hFy : shearerF y = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (y - 1) * t) := by
        simp [shearerF, not_le.mpr hyp]
      rw [hF0, hFy]
      refine intervalIntegral.integral_mono_on zero_le_one
        (shearerF_continuousOn hyp).intervalIntegrable intervalIntegrable_const ?_
      intro t ht
      have hd : 0 < 1 + (y - 1) * t := shearer_denom_pos hyp ht.1 ht.2
      rw [div_le_one hd]
      nlinarith [ht.1, hyp]
  · have hyp : 0 < y := lt_of_lt_of_le hxp hxy
    have hFx : shearerF x = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (x - 1) * t) := by
      simp [shearerF, not_le.mpr hxp]
    have hFy : shearerF y = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (y - 1) * t) := by
      simp [shearerF, not_le.mpr hyp]
    rw [hFx, hFy]
    refine intervalIntegral.integral_mono_on zero_le_one
      (shearerF_continuousOn hyp).intervalIntegrable
      (shearerF_continuousOn hxp).intervalIntegrable ?_
    intro t ht
    have hdx : 0 < 1 + (x - 1) * t := shearer_denom_pos hxp ht.1 ht.2
    have hdy : 0 < 1 + (y - 1) * t := shearer_denom_pos hyp ht.1 ht.2
    have hle : 1 + (x - 1) * t ≤ 1 + (y - 1) * t := by nlinarith [ht.1, hxy]
    exact div_le_div_of_nonneg_left (by linarith [ht.2]) hdx hle

/-- Closed form `shearerF x = (x * log x - x + 1) / (x - 1)^2` for `x > 1`. -/
lemma shearerF_eq_of_gt_one {x : ℝ} (hx : 1 < x) :
    shearerF x = (x * Real.log x - x + 1) / (x - 1) ^ 2 := by
  have hxp : 0 < x := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  let H : ℝ → ℝ := fun t => (x * Real.log (1 + (x - 1) * t) - (x - 1) * t) / (x - 1) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((1 - t) / (1 + (x - 1) * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd : 0 < 1 + (x - 1) * t := shearer_denom_pos hxp ht.1 ht.2
    have hlin : HasDerivAt (fun s : ℝ => 1 + (x - 1) * s) (x - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + (x - 1) * s) (0 + (x - 1) * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (x - 1))
      rwa [show (0 : ℝ) + (x - 1) * 1 = x - 1 by ring] at h1
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + (x - 1) * s))
        ((x - 1) / (1 + (x - 1) * t)) t := by
      simpa [div_eq_mul_inv] using hlin.log (ne_of_gt hd)
    have hnum : HasDerivAt (fun s : ℝ => x * Real.log (1 + (x - 1) * s) - (x - 1) * s)
        (x * ((x - 1) / (1 + (x - 1) * t)) - (x - 1)) t := by
      have h1 := hlog.const_mul x
      have h2 : HasDerivAt (fun s : ℝ => (x - 1) * s) (x - 1) t := by
        simpa using (hasDerivAt_id t).const_mul (x - 1)
      exact h1.sub h2
    have hq := hnum.div_const ((x - 1) ^ 2)
    have hEq : (x * ((x - 1) / (1 + (x - 1) * t)) - (x - 1)) / (x - 1) ^ 2 =
        (1 - t) / (1 + (x - 1) * t) := by
      set D : ℝ := 1 + (x - 1) * t
      have hD : D ≠ 0 := ne_of_gt hd
      have hDen : (x - 1) ^ 2 * D ≠ 0 := mul_ne_zero (pow_ne_zero 2 hxm1) hD
      apply mul_right_cancel₀ hDen
      have h1 : (x * ((x - 1) / D) - (x - 1)) / (x - 1) ^ 2 * ((x - 1) ^ 2 * D) =
          (x * ((x - 1) / D) - (x - 1)) * D := by
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hxm1)]
      have h2 : (1 - t) / D * ((x - 1) ^ 2 * D) = (1 - t) * (x - 1) ^ 2 := by
        rw [mul_comm ((x - 1) ^ 2) D, ← mul_assoc, div_mul_cancel₀ _ hD]
      rw [h1, h2, sub_mul, mul_assoc, div_mul_cancel₀ _ hD]
      dsimp only [D]
      ring
    rwa [hEq] at hq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (shearerF_continuousOn hxp).intervalIntegrable
  have hF : shearerF x = ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (x - 1) * t) := by
    simp [shearerF, not_le.mpr hxp]
  rw [hF, hftc]
  dsimp only [H]
  have h1 : 1 + (x - 1) * (1 : ℝ) = x := by ring
  have h0 : 1 + (x - 1) * (0 : ℝ) = 1 := by ring
  rw [h1, h0, Real.log_one]
  ring

/-- Immediate lower bound `1 / (x + 1) ≤ shearerF x` for `x ≥ 1` directly from `shearer_ode`. -/
lemma shearerF_ge_inv_add_one {x : ℝ} (hx : 1 ≤ x) : 1 / (x + 1) ≤ shearerF x := by
  have hxp : 0 < x := by linarith
  have hode := shearer_ode hxp
  have hg := shearerG_nonpos hxp
  have hnonpos : (x ^ 2 - x) * shearerG x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hg
  have h1 : 1 ≤ (1 + x) * shearerF x := by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Logarithmic lower bound `shearerF x ≥ (Real.log x - 1) / x` for `x ≥ 3`. -/
lemma shearerF_ge_log_sub_one_div {x : ℝ} (hx : 3 ≤ x) :
    (Real.log x - 1) / x ≤ shearerF x := by
  rw [shearerF_eq_of_gt_one (by linarith)]
  have hlog3 : 1 ≤ Real.log x := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp 1 ≤ x := by linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hnum_nonneg : 0 ≤ x * (Real.log x - 1) := by nlinarith
  have hnum_le : x * (Real.log x - 1) ≤ x * Real.log x - x + 1 := by linarith
  have hden_pos : 0 < (x - 1) ^ 2 := by nlinarith
  have hden_le : (x - 1) ^ 2 ≤ x ^ 2 := by nlinarith
  calc (Real.log x - 1) / x
      = (x * (Real.log x - 1)) / x ^ 2 := by field_simp [show x ≠ 0 by linarith]
    _ ≤ (x * (Real.log x - 1)) / (x - 1) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    _ ≤ (x * Real.log x - x + 1) / (x - 1) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

/-- Double-counting edge removal in a triangle-free graph upon deleting closed neighborhood `N[v]`:
twice the remaining edges plus `2 * ∑ u ∈ N(v), deg(u)` equals `∑ x, deg(x)`. -/
lemma triangleFree_delete_closedNbhd_deg_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (v : Fin n) :
    let R : Finset (Fin n) := Finset.univ \ insert v (G.neighborFinset v)
    (∑ x ∈ R, (G.neighborFinset x ∩ R).card) + 2 * (∑ u ∈ G.neighborFinset v, G.degree u) =
      ∑ x : Fin n, G.degree x := by
  intro R
  let A : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
  let A1 : Finset (Fin n × Fin n) := A.filter (fun p => p.1 ∈ G.neighborFinset v)
  let A2 : Finset (Fin n × Fin n) := A.filter (fun p => p.2 ∈ G.neighborFinset v)
  let A3 : Finset (Fin n × Fin n) := A.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)
  have hA_card : A.card = ∑ x : Fin n, G.degree x := by
    simp only [A, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  have hA1_card : A1.card = ∑ u ∈ G.neighborFinset v, G.degree u := by
    simp only [A1, A, Finset.filter_filter, Finset.card_filter, Finset.sum_product]
    have h1 : ∀ x : Fin n, (∑ y : Fin n, if G.Adj x y ∧ x ∈ G.neighborFinset v then 1 else 0) =
        if x ∈ G.neighborFinset v then G.degree x else 0 := by
      intro x
      by_cases hx : x ∈ G.neighborFinset v
      · simp only [hx, and_true, ↓reduceIte]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      · simp [hx]
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext x; simp
  have hA2_card : A2.card = ∑ u ∈ G.neighborFinset v, G.degree u := by
    simp only [A2, A, Finset.filter_filter, Finset.card_filter, Finset.sum_product_right]
    have h2 : ∀ y : Fin n, (∑ x : Fin n, if G.Adj x y ∧ y ∈ G.neighborFinset v then 1 else 0) =
        if y ∈ G.neighborFinset v then G.degree y else 0 := by
      intro y
      by_cases hy : y ∈ G.neighborFinset v
      · simp only [hy, and_true, ↓reduceIte]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, adj_comm]
      · simp [hy]
    simp_rw [h2, ← Finset.sum_filter]
    congr 1; ext y; simp
  have hA3_card : A3.card = ∑ x ∈ R, (G.neighborFinset x ∩ R).card := by
    simp only [A3, A, Finset.filter_filter, Finset.card_filter, Finset.sum_product]
    have h3 : ∀ x : Fin n, (∑ y : Fin n, if G.Adj x y ∧ x ∈ R ∧ y ∈ R then 1 else 0) =
        if x ∈ R then (G.neighborFinset x ∩ R).card else 0 := by
      intro x
      by_cases hx : x ∈ R
      · simp only [hx, true_and, ↓reduceIte]
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      · simp [hx]
    simp_rw [h3, ← Finset.sum_filter]
    congr 1; ext x; simp
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [A1, A2, A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at h1 h2
    exact (triangleFree_iff G).mp htf v x y h1.2 h1.1 h2.2
  have hdisj13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h3
    simp only [A1, A3, R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert] at h1 h3
    exact h3.2.1.2 (Or.inr h1.2)
  have hdisj23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h2 h3
    simp only [A2, A3, R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert] at h2 h3
    exact h3.2.2.2 (Or.inr h2.2)
  have hunion : A = A3 ∪ (A1 ∪ A2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, A1, A2, A3, A, R, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro hxy
      by_cases hxN : G.Adj v x
      · exact Or.inr (Or.inl ⟨hxy, hxN⟩)
      · by_cases hyN : G.Adj v y
        · exact Or.inr (Or.inr ⟨hxy, hyN⟩)
        · by_cases hxv : x = v
          · subst hxv; exact absurd hxy hyN
          · by_cases hyv : y = v
            · subst hyv; exact absurd hxy.symm hxN
            · exact Or.inl ⟨hxy, not_or.mpr ⟨hxv, hxN⟩, not_or.mpr ⟨hyv, hyN⟩⟩
    · rintro (⟨hxy, _⟩ | ⟨hxy, _⟩ | ⟨hxy, _⟩) <;> exact hxy
  have hdisj3_12 : Disjoint A3 (A1 ∪ A2) :=
    Finset.disjoint_union_right.mpr ⟨hdisj13.symm, hdisj23.symm⟩
  have hcard_eq : A.card = A3.card + (A1.card + A2.card) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj3_12, Finset.card_union_of_disjoint hdisj12]
  omega

/-- Double counting `∑ v, ∑ u ∈ N(v), deg(u) = ∑ u, (deg u)^2`. -/
lemma sum_neighbor_degree_eq_sum_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by
  have h1 : ∀ v : Fin n, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      ∑ u : Fin n, if G.Adj v u then (G.degree u : ℝ) else 0 := by
    intro v
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h2 : (∑ v : Fin n, if G.Adj v u then (G.degree u : ℝ) else 0) =
      ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset, adj_comm]
  rw [h2, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  ring

/-- **Shearer's 1983 Theorem** (proved completely from scratch):
Every triangle-free graph `G` on `n` vertices with average degree `d` contains an independent set
of size at least `n * shearerF d`. -/
theorem shearer_indep_bound :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
      ∃ I : Finset (Fin n), IsIndepFinset G I ∧
        (n : ℝ) * shearerF (if n = 0 then 0 else (∑ v : Fin n, (G.degree v : ℝ)) / (n : ℝ)) ≤
          (I.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ htf
    classical
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨∅, fun u hu => by simp at hu, by simp⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let Dsum : ℝ := ∑ v : Fin n, (G.degree v : ℝ)
    let d : ℝ := Dsum / (n : ℝ)
    have hd_nonneg : 0 ≤ d := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hn_pos)
    by_cases hd0 : d = 0
    · -- Edge-free graph: all vertices form an independent set of size n = n * shearerF 0
      have hdeg0 : ∀ v : Fin n, G.degree v = 0 := by
        have hD0 : Dsum = 0 := by
          have : Dsum / (n : ℝ) = 0 := hd0
          exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hn_pos)
        intro v
        have hle : (G.degree v : ℝ) ≤ Dsum :=
          Finset.single_le_sum (fun u _ => Nat.cast_nonneg (G.degree u)) (Finset.mem_univ v)
        have : (G.degree v : ℝ) = 0 := le_antisymm (hD0 ▸ hle) (Nat.cast_nonneg _)
        exact Nat.cast_eq_zero.mp this
      refine ⟨Finset.univ, ?_, ?_⟩
      · intro u _ v _ huv
        have h1 : 1 ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
        have := hdeg0 u
        omega
      · have hzero : (∑ v : Fin n, (G.degree v : ℝ)) / (n : ℝ) = 0 := hd0
        simp [hn0, hzero, shearerF]
    · -- d > 0: apply averaging over N[v] deletion + Cauchy-Schwarz + shearer_ode
      have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      -- Pick a maximum independent finset I_max of G
      let indepSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => IsIndepFinset G I)
      have hne : indepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => by simp at h⟩⟩
      obtain ⟨Imax, hImax_mem, hImax_max⟩ := Finset.exists_max_image indepSets Finset.card hne
      have hImax_indep : IsIndepFinset G Imax := (Finset.mem_filter.mp hImax_mem).2
      refine ⟨Imax, hImax_indep, ?_⟩
      simp only [hn0, ↓reduceIte]
      change (n : ℝ) * shearerF d ≤ (Imax.card : ℝ)
      -- Per-vertex bound using IH on G - N[v]
      have hv_bound : ∀ v : Fin n,
          1 + ((n : ℝ) - (G.degree v : ℝ) - 1) * shearerF d +
            (d * (G.degree v : ℝ) + d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) *
              shearerG d ≤ (Imax.card : ℝ) := by
        intro v
        let Nv : Finset (Fin n) := insert v (G.neighborFinset v)
        let R : Finset (Fin n) := Finset.univ \ Nv
        have hNv_card : Nv.card = G.degree v + 1 := by
          rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
        have hNv_le : Nv.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ Nv
        have hR_card : R.card = n - (G.degree v + 1) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hNv_card]
        have hR_lt : R.card < n := by omega
        have hR_real : (R.card : ℝ) = (n : ℝ) - (G.degree v : ℝ) - 1 := by
          have : G.degree v + 1 ≤ n := by omega
          rw [hR_card, Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
          ring
        -- Build induced graph H on Fin R.card
        let e : Fin R.card ≃ {x : Fin n // x ∈ R} :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let H : SimpleGraph (Fin R.card) := (G.induce {x : Fin n | x ∈ R}).comap e
        have htfH : H.CliqueFree 3 := by
          rw [triangleFree_iff] at htf ⊢
          intro a b c hab hbc hac
          exact htf (e a).1 (e b).1 (e c).1 hab hbc hac
        obtain ⟨J, hJ_indep, hJ_bound⟩ := ih R.card hR_lt H htfH
        -- Lift J to I_v = insert v (J.image (fun i => (e i).1))
        let Iv : Finset (Fin n) := insert v (J.image (fun i => (e i).1))
        have hv_not_img : v ∉ J.image (fun i => (e i).1) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          have hRmem : (e i).1 ∈ R := (e i).2
          rw [hi] at hRmem
          simp [R, Nv] at hRmem
        have hIv_card : Iv.card = J.card + 1 := by
          rw [Finset.card_insert_of_notMem hv_not_img]
          rw [Finset.card_image_of_injective J (fun a b h => e.injective (Subtype.ext h))]
        have hIv_indep : IsIndepFinset G Iv := by
          intro x hx y hy hxy
          simp only [Iv, Finset.mem_insert, Finset.mem_image] at hx hy
          rcases hx with hxv | ⟨i, hi, hxi⟩
          · rcases hy with hyv | ⟨j, hj, hyj⟩
            · rw [hxv, hyv] at hxy
              exact G.loopless.irrefl v hxy
            · have hjR : (e j).1 ∈ R := (e j).2
              have hnot : ¬ G.Adj v (e j).1 := by
                intro hadj
                have : (e j).1 ∈ Nv := Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
                exact (Finset.mem_sdiff.mp hjR).2 this
              rw [hxv, ← hyj] at hxy
              exact hnot hxy
          · rcases hy with hyv | ⟨j, hj, hyj⟩
            · have hiR : (e i).1 ∈ R := (e i).2
              have hnot : ¬ G.Adj v (e i).1 := by
                intro hadj
                have : (e i).1 ∈ Nv := Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
                exact (Finset.mem_sdiff.mp hiR).2 this
              rw [hyv, ← hxi] at hxy
              exact hnot hxy.symm
            · rw [← hxi, ← hyj] at hxy
              exact hJ_indep i hi j hj hxy
        have hIv_le : (J.card : ℝ) + 1 ≤ (Imax.card : ℝ) := by
          have hle : Iv.card ≤ Imax.card :=
            hImax_max Iv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIv_indep⟩)
          have : J.card + 1 ≤ Imax.card := by omega
          exact_mod_cast this
        -- Compute sum of degrees in H
        have hH_deg : ∀ i : Fin R.card, H.degree i = (G.neighborFinset (e i).1 ∩ R).card := by
          intro i
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
          · intro j hj
            rw [SimpleGraph.mem_neighborFinset] at hj
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hj, (e j).2⟩
          · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
          · intro y hy
            rcases Finset.mem_inter.mp hy with ⟨hyN, hyR⟩
            refine ⟨e.symm ⟨y, hyR⟩, ?_, by simp⟩
            rw [SimpleGraph.mem_neighborFinset]
            change G.Adj (e i).1 (e (e.symm ⟨y, hyR⟩)).1
            simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hyN
        have hH_sum_nat : ∑ i : Fin R.card, H.degree i = ∑ x ∈ R, (G.neighborFinset x ∩ R).card := by
          simp_rw [hH_deg]
          refine Finset.sum_bij (fun i _ => (e i).1) (fun i _ => (e i).2)
            (fun a _ b _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
          intro x hx
          exact ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
        have hdel_nat : (∑ i : Fin R.card, H.degree i) +
            2 * (∑ u ∈ G.neighborFinset v, G.degree u) = ∑ x : Fin n, G.degree x := by
          have h := triangleFree_delete_closedNbhd_deg_sum G htf v
          dsimp only at h
          rw [hH_sum_nat]
          exact h
        have hH_sum_real : (∑ i : Fin R.card, (H.degree i : ℝ)) =
            (n : ℝ) * d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
          have h1 : (∑ i : Fin R.card, (H.degree i : ℝ)) +
              2 * (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = Dsum := by
            have hcast : ((∑ i : Fin R.card, H.degree i : ℕ) : ℝ) +
                2 * ((∑ u ∈ G.neighborFinset v, G.degree u : ℕ) : ℝ) =
                ((∑ x : Fin n, G.degree x : ℕ) : ℝ) := by
              exact_mod_cast hdel_nat
            simpa [Dsum, Nat.cast_sum] using hcast
          have hD : Dsum = (n : ℝ) * d := by
            dsimp only [d]; field_simp [ne_of_gt hn_pos]
          linarith
        -- Apply shearerF_tangent at d > 0 and δ_v ≥ 0
        let δv : ℝ := if R.card = 0 then 0 else (∑ i : Fin R.card, (H.degree i : ℝ)) / (R.card : ℝ)
        have hδv_nonneg : 0 ≤ δv := by
          dsimp only [δv]
          split_ifs with h0
          · exact le_rfl
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmδ : (R.card : ℝ) * δv = ∑ i : Fin R.card, (H.degree i : ℝ) := by
          dsimp only [δv]
          split_ifs with h0
          · simp only [h0, Nat.cast_zero, zero_mul]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            exact Fin.elim0 (h0 ▸ i)
          · have hRpos : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
            field_simp [hRpos]
        have htan := shearerF_tangent hd_pos hδv_nonneg
        have hmul : (R.card : ℝ) * (shearerF d + (δv - d) * shearerG d) ≤
            (R.card : ℝ) * shearerF δv :=
          mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg _)
        have hlhs : (R.card : ℝ) * (shearerF d + (δv - d) * shearerG d) =
            ((n : ℝ) - (G.degree v : ℝ) - 1) * shearerF d +
              (d * (G.degree v : ℝ) + d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) *
                shearerG d := by
          calc (R.card : ℝ) * (shearerF d + (δv - d) * shearerG d)
              = (R.card : ℝ) * shearerF d + ((R.card : ℝ) * δv - (R.card : ℝ) * d) * shearerG d := by ring
            _ = ((n : ℝ) - (G.degree v : ℝ) - 1) * shearerF d +
                (((n : ℝ) * d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
                  ((n : ℝ) - (G.degree v : ℝ) - 1) * d) * shearerG d := by
                  rw [hmδ, hH_sum_real, hR_real]
            _ = _ := by ring
        have hJ_bound' : (R.card : ℝ) * shearerF δv ≤ (J.card : ℝ) := hJ_bound
        linarith
      -- Sum hv_bound over all v : Fin n
      have hsum_le : ∑ v : Fin n,
          (1 + ((n : ℝ) - (G.degree v : ℝ) - 1) * shearerF d +
            (d * (G.degree v : ℝ) + d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) *
              shearerG d) ≤ ∑ _v : Fin n, (Imax.card : ℝ) :=
        Finset.sum_le_sum fun v _ => hv_bound v
      have hD : Dsum = (n : ℝ) * d := by
        dsimp only [d]; field_simp [ne_of_gt hn_pos]
      have hsum_deg : ∑ v : Fin n, (G.degree v : ℝ) = (n : ℝ) * d := hD
      have hsum_rhs : ∑ _v : Fin n, (Imax.card : ℝ) = (n : ℝ) * (Imax.card : ℝ) := by
        simp [nsmul_eq_mul]
      -- Variance identity (Cauchy-Schwarz): 0 ≤ ∑ (deg u - d)^2 => n * d^2 ≤ ∑ (deg u)^2
      have hsq_ge : (n : ℝ) * d ^ 2 ≤ ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by
        have hvar : 0 ≤ ∑ u : Fin n, ((G.degree u : ℝ) - d) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ u : Fin n, ((G.degree u : ℝ) - d) ^ 2 =
            (∑ u : Fin n, (G.degree u : ℝ) ^ 2) - (n : ℝ) * d ^ 2 := by
          have hterm : ∀ u : Fin n, ((G.degree u : ℝ) - d) ^ 2 =
              (G.degree u : ℝ) ^ 2 - 2 * d * (G.degree u : ℝ) + d ^ 2 := fun u => by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_deg]
          ring
        linarith
      have hsum_lhs : ∑ v : Fin n,
          (1 + ((n : ℝ) - (G.degree v : ℝ) - 1) * shearerF d +
            (d * (G.degree v : ℝ) + d - 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) *
              shearerG d) =
          (n : ℝ) + (n : ℝ) * ((n : ℝ) - d - 1) * shearerF d +
            ((n : ℝ) * (d ^ 2 + d) - 2 * ∑ u : Fin n, (G.degree u : ℝ) ^ 2) * shearerG d := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hsum_deg, sum_neighbor_degree_eq_sum_sq]
        ring
      have hcs_g : -((n : ℝ) * (d ^ 2 - d)) * shearerG d ≤
          ((n : ℝ) * (d ^ 2 + d) - 2 * ∑ u : Fin n, (G.degree u : ℝ) ^ 2) * shearerG d := by
        have hcoef : (n : ℝ) * (d ^ 2 + d) - 2 * ∑ u : Fin n, (G.degree u : ℝ) ^ 2 ≤
            -((n : ℝ) * (d ^ 2 - d)) := by linarith
        exact mul_le_mul_of_nonpos_right hcoef (shearerG_nonpos hd_pos)
      have hode := shearer_ode hd_pos
      have hfinal : (n : ℝ) * ((n : ℝ) * shearerF d) ≤ (n : ℝ) * (Imax.card : ℝ) := by
        have hcomb : (n : ℝ) + (n : ℝ) * ((n : ℝ) - d - 1) * shearerF d -
            (n : ℝ) * (d ^ 2 - d) * shearerG d = (n : ℝ) * ((n : ℝ) * shearerF d) := by
          have : (n : ℝ) * (1 - ((1 + d) * shearerF d + (d ^ 2 - d) * shearerG d)) = 0 := by
            rw [hode]; ring
          linarith
        linarith
      exact le_of_mul_le_mul_left hfinal hn_pos

/- ## Section 6: Asymptotic Lower Bounds & Exact Upstream `graver_yackel` -/

/-- Every triangle-free graph on `n ≥ 1` vertices has an independent set `I` satisfying
`|I| ≥ n * shearerF |I|` and `|I| * (|I| + 1) ≥ n`. -/
lemma triangleFree_exists_indep_shearer {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (htf : G.CliqueFree 3) :
    ∃ I : Finset (Fin n), IsIndepFinset G I ∧ 1 ≤ I.card ∧
      (n : ℝ) * shearerF (I.card : ℝ) ≤ (I.card : ℝ) ∧
      n ≤ I.card * (I.card + 1) := by
  classical
  let indepSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => IsIndepFinset G I)
  have hne : indepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => by simp at h⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indepSets Finset.card hne
  have hIindep : IsIndepFinset G I := (Finset.mem_filter.mp hImem).2
  -- Singleton is independent, so |I| ≥ 1
  have hI1 : 1 ≤ I.card := by
    let v0 : Fin n := ⟨0, by omega⟩
    have hs : IsIndepFinset G ({v0} : Finset (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      subst ha; subst hb
      exact G.loopless.irrefl v0 hab
    have hle := hImax {v0} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    simpa using hle
  -- Every neighborhood is independent, so degree v ≤ |I| for all v, hence d ≤ |I|
  have hdeg_le : ∀ v : Fin n, G.degree v ≤ I.card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact hImax (G.neighborFinset v)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neighborFinset_isIndep G htf v⟩)
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let d : ℝ := (∑ v : Fin n, (G.degree v : ℝ)) / (n : ℝ)
  have hd_nonneg : 0 ≤ d := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hd_le : d ≤ (I.card : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ v : Fin n, (G.degree v : ℝ)
        ≤ ∑ _v : Fin n, (I.card : ℝ) := Finset.sum_le_sum fun v _ => Nat.cast_le.mpr (hdeg_le v)
      _ = (I.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  -- Apply Shearer's theorem
  obtain ⟨J, hJindep, hJbound⟩ := shearer_indep_bound n G htf
  have hJ_le : (J.card : ℝ) ≤ (I.card : ℝ) :=
    Nat.cast_le.mpr (hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJindep⟩))
  simp only [hn0, ↓reduceIte] at hJbound
  have hanti : shearerF (I.card : ℝ) ≤ shearerF d := shearerF_antitone hd_nonneg hd_le
  have hshearer : (n : ℝ) * shearerF (I.card : ℝ) ≤ (I.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hanti (le_of_lt hn_pos)) (hJbound.trans hJ_le)
  -- Deduce n ≤ |I| * (|I| + 1) from shearerF_ge_inv_add_one
  have hquad_real : (n : ℝ) ≤ (I.card : ℝ) * ((I.card : ℝ) + 1) := by
    have hI1r : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI1
    have hinv := shearerF_ge_inv_add_one hI1r
    have h1 : (n : ℝ) * (1 / ((I.card : ℝ) + 1)) ≤ (I.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hinv (le_of_lt hn_pos)) hshearer
    rw [mul_one_div, div_le_iff₀ (by linarith)] at h1
    exact h1
  have hquad : n ≤ I.card * (I.card + 1) := by
    exact_mod_cast hquad_real
  exact ⟨I, hIindep, hI1, hshearer, hquad⟩

/-- Explicit Shearer independence lower bound in terms of `n` alone:
for every triangle-free graph on `n ≥ 9` vertices, there exists an independent set `I` with
`|I|^2 ≥ n * ((1 / 2) * Real.log n - 3 / 2)`. -/
theorem triangleFree_exists_indep_log {n : ℕ} (hn : 9 ≤ n)
    (G : SimpleGraph (Fin n)) (htf : G.CliqueFree 3) :
    ∃ I : Finset (Fin n), IsIndepFinset G I ∧
      (n : ℝ) * ((1 / 2) * Real.log (n : ℝ) - 3 / 2) ≤ (I.card : ℝ) ^ 2 := by
  obtain ⟨I, hIindep, hI1, hshearer, hquad⟩ := triangleFree_exists_indep_shearer (by omega) G htf
  have hI3 : 3 ≤ I.card := by
    by_contra hlt
    push Not at hlt
    have : I.card ≤ 2 := by omega
    have : I.card * (I.card + 1) ≤ 2 * 3 := Nat.mul_le_mul this (by omega)
    omega
  have hI3r : (3 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI3
  have hIpos : (0 : ℝ) < (I.card : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- n ≤ 2 * |I|^2 => log |I| ≥ (1/2) log n - 1/2
  have hn_le_2sq : (n : ℝ) ≤ 2 * (I.card : ℝ) ^ 2 := by
    have hq : (n : ℝ) ≤ (I.card : ℝ) * ((I.card : ℝ) + 1) := by exact_mod_cast hquad
    nlinarith
  have hlog_I : (1 / 2) * Real.log (n : ℝ) - 1 / 2 ≤ Real.log (I.card : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * (I.card : ℝ) ^ 2) :=
      Real.log_le_log hnr_pos hn_le_2sq
    rw [Real.log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hIpos)), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have := Real.log_le_log (by norm_num) h2e
      rwa [Real.log_exp] at this
    push_cast at h1
    linarith
  -- Apply shearerF_ge_log_sub_one_div
  have hf := shearerF_ge_log_sub_one_div hI3r
  have hstep : (n : ℝ) * ((Real.log (I.card : ℝ) - 1) / (I.card : ℝ)) ≤ (I.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hf (le_of_lt hnr_pos)) hshearer
  have hsq : (n : ℝ) * (Real.log (I.card : ℝ) - 1) ≤ (I.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hstep (le_of_lt hIpos)
    have hcancel : (n : ℝ) * ((Real.log (I.card : ℝ) - 1) / (I.card : ℝ)) * (I.card : ℝ) =
        (n : ℝ) * (Real.log (I.card : ℝ) - 1) := by
      field_simp [ne_of_gt hIpos]
    rw [hcancel] at this
    nlinarith
  have hfinal : (n : ℝ) * ((1 / 2) * Real.log (n : ℝ) - 3 / 2) ≤ (I.card : ℝ) ^ 2 := by
    have : (1 / 2) * Real.log (n : ℝ) - 3 / 2 ≤ Real.log (I.card : ℝ) - 1 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left this (le_of_lt hnr_pos)) hsq
  exact ⟨I, hIindep, hfinal⟩

/-- Quadratic lower bound `k^2 / 16 ≤ h3 k` for ALL `k : ℕ`, obtained by telescoping the
`√(h3 (j+1)) - √(h3 j) ≥ 1/4` step. -/
theorem h3_quad_lower (k : ℕ) : ((k : ℝ) ^ 2) / 16 ≤ (Erdos1013.h3 k : ℝ) := by
  have hsqrt : (k : ℝ) / 4 ≤ Real.sqrt (Erdos1013.h3 k : ℝ) := by
    induction k with
    | zero => simp [h3_zero]
    | succ j ih =>
      have hn1 : 1 ≤ Erdos1013.h3 (j + 1) := le_trans (by omega) (le_h3 (j + 1))
      obtain ⟨G, htf, hchi⟩ := h3_spec (j + 1)
      obtain ⟨I, hIindep, hI1, _, hquad⟩ := triangleFree_exists_indep_shearer hn1 G htf
      have hstep := h3_indep_step G htf (by rw [hchi]) I hIindep
      have hmono : (Erdos1013.h3 j : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) :=
        Nat.cast_le.mpr (h3_mono (Nat.le_succ j))
      have ha_ge : Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) / 2 ≤ (I.card : ℝ) := by
        have hq : (Erdos1013.h3 (j + 1) : ℝ) ≤ 4 * (I.card : ℝ) ^ 2 := by
          have hqr : (Erdos1013.h3 (j + 1) : ℝ) ≤ (I.card : ℝ) * ((I.card : ℝ) + 1) := by
            exact_mod_cast hquad
          have hI1r : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI1
          nlinarith
        have hsq := Real.sqrt_le_sqrt hq
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4] at hsq
        linarith
      have hsqrt_pos : 0 < Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hsum_le : Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ) ≤
          2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) := by
        have := Real.sqrt_le_sqrt hmono
        linarith
      have hdiff_sq : (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
          (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ)) =
          (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := by
        have h1 : Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) ^ 2 = (Erdos1013.h3 (j + 1) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (Erdos1013.h3 j : ℝ) ^ 2 = (Erdos1013.h3 j : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith
      have hdiff_ge : (I.card : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := by
        have : (Erdos1013.h3 j : ℝ) + (I.card : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) := by
          exact_mod_cast hstep
        linarith
      have hinc : 1 / 4 ≤ Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ) := by
        have hnonneg : 0 ≤ Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt hmono)
        have h1 : Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) / 2 ≤
            (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
              (2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ)) := by
          calc Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) / 2
              ≤ (I.card : ℝ) := ha_ge
            _ ≤ (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := hdiff_ge
            _ = (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
                (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ)) :=
                  hdiff_sq.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hnonneg
        nlinarith
      push_cast
      linarith
  have hsq : ((k : ℝ) / 4) ^ 2 ≤ (Real.sqrt (Erdos1013.h3 k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrt 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  linarith

/-- **Unconditional Shearer asymptotic lower bound for Erdős Problem #1013**:
for every `ε > 0`, eventually `(1 / 4 - ε) * k^2 * log k ≤ h3 k`. -/
theorem h3_quarter_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (1 / 4 - ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (Erdos1013.h3 k : ℝ) := by
  intro ε hε
  let δ : ℝ := min (1 / 8) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_leε : δ ≤ ε / 2 := min_le_right _ _
  -- Threshold on k so that:
  -- (1) δ * k ≥ 12 (hence m = ⌈δ k⌉ ≤ k, k - m ≥ (1 - 2δ) k, and (j+1)^2 / 16 ≥ 9 for j ≥ m)
  -- (2) (2δ - δ^2) * log k ≥ 3/2 - (1/2) * log(δ^2 / 16)
  have hcoef_pos : 0 < 2 * δ - δ ^ 2 := by nlinarith
  let C : ℝ := 3 / 2 - (1 / 2) * Real.log (δ ^ 2 / 16)
  have hlog_tendsto : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ k : ℕ in atTop, 12 / δ ≤ (k : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 / δ))
  have hev2 : ∀ᶠ k : ℕ in atTop, max 1 (C / (2 * δ - δ ^ 2)) ≤ Real.log (k : ℝ) :=
    hlog_tendsto.eventually_ge_atTop (max 1 (C / (2 * δ - δ ^ 2)))
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hδk : 12 ≤ δ * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hk1 (le_of_lt hδ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ_pos)] at this
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hk2)
  have hlogk_ge : C ≤ (2 * δ - δ ^ 2) * Real.log (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hk2) (le_of_lt hcoef_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hcoef_pos)] at h
  let m : ℕ := Nat.ceil (δ * (k : ℝ))
  have hm_ge : δ * (k : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < δ * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hm_le_k : m ≤ k := by
    have : (m : ℝ) ≤ (k : ℝ) := by nlinarith
    exact_mod_cast this
  -- Per-step √h3 increment for j ∈ [m, k)
  have hstep_inc : ∀ j : ℕ, m ≤ j →
      ((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ)) ≤
        Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ) := by
    intro j hj
    have hj_ge : δ * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have hjm : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      push_cast
      linarith
    have hn_ge_quad : (δ ^ 2 / 16) * (k : ℝ) ^ 2 ≤ (Erdos1013.h3 (j + 1) : ℝ) := by
      have hq := h3_quad_lower (j + 1)
      have hsq : (δ * (k : ℝ)) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hj_ge 2
      linarith
    have hn9_real : (9 : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) := by nlinarith
    have hn9 : 9 ≤ Erdos1013.h3 (j + 1) := by exact_mod_cast hn9_real
    obtain ⟨G, htf, hchi⟩ := h3_spec (j + 1)
    obtain ⟨I, hIindep, hIlog⟩ := triangleFree_exists_indep_log hn9 G htf
    have hdel := h3_indep_step G htf (by rw [hchi]) I hIindep
    have hlog_n : Real.log (δ ^ 2 / 16) + 2 * Real.log (k : ℝ) ≤
        Real.log (Erdos1013.h3 (j + 1) : ℝ) := by
      have hpos1 : 0 < δ ^ 2 / 16 := by positivity
      have hkpos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have h1 := Real.log_le_log (mul_pos hpos1 (sq_pos_of_pos hkpos)) hn_ge_quad
      rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt (sq_pos_of_pos hkpos)), Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hinner : (1 - δ) ^ 2 * Real.log (k : ℝ) ≤
        (1 / 2) * Real.log (Erdos1013.h3 (j + 1) : ℝ) - 3 / 2 := by
      dsimp only [C] at hlogk_ge
      linarith
    have hIsq : (Erdos1013.h3 (j + 1) : ℝ) * ((1 - δ) ^ 2 * Real.log (k : ℝ)) ≤ (I.card : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)) hIlog
    have hI_ge : (1 - δ) * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) * Real.sqrt (Real.log (k : ℝ)) ≤
        (I.card : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hIsq
      rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h1
      linarith
    have hmono : (Erdos1013.h3 j : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) :=
      Nat.cast_le.mpr (h3_mono (Nat.le_succ j))
    have hsqrt_pos : 0 < Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) :=
      Real.sqrt_pos.mpr (by linarith)
    have hsum_le : Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ) ≤
        2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) := by
      have := Real.sqrt_le_sqrt hmono; linarith
    have hdiff_sq : (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
        (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ)) =
        (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (Erdos1013.h3 (j + 1)))
      have h2 := Real.sq_sqrt (Nat.cast_nonneg (Erdos1013.h3 j))
      nlinarith
    have hdiff_ge : (I.card : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := by
      have : (Erdos1013.h3 j : ℝ) + (I.card : ℝ) ≤ (Erdos1013.h3 (j + 1) : ℝ) := by
        exact_mod_cast hdel
      linarith
    have hnonneg : 0 ≤ Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hmono)
    have hcomb : ((1 - δ) / 2 * Real.sqrt (Real.log (k : ℝ))) *
        (2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ)) ≤
        (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
          (2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ)) := by
      have hrewrite : ((1 - δ) / 2 * Real.sqrt (Real.log (k : ℝ))) *
          (2 * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ)) =
          (1 - δ) * Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) * Real.sqrt (Real.log (k : ℝ)) := by ring
      rw [hrewrite]
      calc _ ≤ (I.card : ℝ) := hI_ge
        _ ≤ (Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ) := hdiff_ge
        _ = (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) - Real.sqrt (Erdos1013.h3 j : ℝ)) *
            (Real.sqrt (Erdos1013.h3 (j + 1) : ℝ) + Real.sqrt (Erdos1013.h3 j : ℝ)) :=
              hdiff_sq.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hnonneg
    exact le_of_mul_le_mul_right hcomb (by linarith)
  -- Telescope from m to k
  have htele : ∀ r : ℕ, ((r : ℝ) * ((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ))) ≤
      Real.sqrt (Erdos1013.h3 (m + r) : ℝ) - Real.sqrt (Erdos1013.h3 m : ℝ) := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_self, le_rfl]
    | succ r ihr =>
      have hinc := hstep_inc (m + r) (Nat.le_add_right m r)
      have heq : m + (r + 1) = (m + r) + 1 := by omega
      rw [heq]
      push_cast
      linarith
  have htele_k := htele (k - m)
  rw [Nat.add_sub_of_le hm_le_k] at htele_k
  have hsqrt_k : ((1 - 2 * δ) * (1 - δ) / 2) * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) ≤
      Real.sqrt (Erdos1013.h3 k : ℝ) := by
    have hkm : (1 - 2 * δ) * (k : ℝ) ≤ ((k - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_le_k]
      have hrew : (1 - 2 * δ) * (k : ℝ) = (k : ℝ) - 2 * (δ * (k : ℝ)) := by ring
      linarith [hm_lt, hδk, hrew]
    have hfactor_nonneg : 0 ≤ ((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hkm hfactor_nonneg
    have h1' : ((1 - 2 * δ) * (1 - δ) / 2) * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) =
        ((1 - 2 * δ) * (k : ℝ)) * (((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ))) := by ring
    have htele_k' : ((k - m : ℕ) : ℝ) * (((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ))) =
        ((k - m : ℕ) : ℝ) * ((1 - δ) / 2) * Real.sqrt (Real.log (k : ℝ)) := by ring
    have h2 : 0 ≤ Real.sqrt (Erdos1013.h3 m : ℝ) := Real.sqrt_nonneg _
    linarith [h1, h1', htele_k, htele_k', h2]
  have hlhs_nonneg : 0 ≤ ((1 - 2 * δ) * (1 - δ) / 2) * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) := by
    have hc : 0 ≤ (1 - 2 * δ) * (1 - δ) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ hlhs_nonneg hsqrt_k 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hcoef_final : 1 / 4 - ε ≤ ((1 - 2 * δ) * (1 - δ) / 2) ^ 2 := by
    have hprod : 1 - 3 * δ ≤ (1 - 2 * δ) * (1 - δ) := by
      have hdiff : (1 - 2 * δ) * (1 - δ) - (1 - 3 * δ) = 2 * δ ^ 2 := by ring
      have hnn : 0 ≤ 2 * δ ^ 2 := by positivity
      linarith
    have hprod_sq : (1 - 3 * δ) ^ 2 ≤ ((1 - 2 * δ) * (1 - δ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hprod 2
    have h1 : 1 - 6 * δ ≤ (1 - 3 * δ) ^ 2 := by
      have hdiff : (1 - 3 * δ) ^ 2 - (1 - 6 * δ) = 9 * δ ^ 2 := by ring
      have hnn : 0 ≤ 9 * δ ^ 2 := by positivity
      linarith
    have h2 : ((1 - 2 * δ) * (1 - δ) / 2) ^ 2 = ((1 - 2 * δ) * (1 - δ)) ^ 2 / 4 := by ring
    linarith [h1, hprod_sq, h2, hδ_leε]
  have hsq_eq : (((1 - 2 * δ) * (1 - δ) / 2) * (k : ℝ) * Real.sqrt (Real.log (k : ℝ))) ^ 2 =
      ((1 - 2 * δ) * (1 - δ) / 2) ^ 2 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hlogk_pos)]
  rw [hsq_eq] at hsq
  have hk2log_nonneg : 0 ≤ (k : ℝ) ^ 2 * Real.log (k : ℝ) :=
    mul_nonneg (sq_nonneg _) (le_of_lt hlogk_pos)
  calc (1 / 4 - ε) * (k : ℝ) ^ 2 * Real.log (k : ℝ)
      = (1 / 4 - ε) * ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by ring
    _ ≤ ((1 - 2 * δ) * (1 - δ) / 2) ^ 2 * ((k : ℝ) ^ 2 * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef_final hk2log_nonneg
    _ = ((1 - 2 * δ) * (1 - δ) / 2) ^ 2 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by ring
    _ ≤ (Erdos1013.h3 k : ℝ) := hsq

/-- Exact upstream theorem matching `Erdos1013.erdos_1013.variants.graver_yackel`:
`∃ c > 0, ∀ᶠ k in atTop, c * (Real.log k / Real.log (Real.log k)) * k^2 ≤ (h3 k : ℝ)`. -/
theorem erdos_1013_graver_yackel :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * (k : ℝ) ^ 2 ≤
        (Erdos1013.h3 k : ℝ) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  have hq := h3_quarter_lower (1 / 8) (by norm_num)
  have hlog_tendsto : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ k : ℕ in atTop, Real.exp 1 ≤ Real.log (k : ℝ) :=
    hlog_tendsto.eventually_ge_atTop (Real.exp 1)
  filter_upwards [hq, hev] with k hqk hk_log
  have hlog_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hk_log
  have hloglog_ge : 1 ≤ Real.log (Real.log (k : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hk_log
    rwa [Real.log_exp] at this
  have hdiv : Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) :=
    div_le_self (le_of_lt hlog_pos) hloglog_ge
  have h1 : (1 / 8 : ℝ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * (k : ℝ) ^ 2 ≤
      (1 / 8 : ℝ) * Real.log (k : ℝ) * (k : ℝ) ^ 2 := by
    have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  linarith

end Erdos1013Proof
