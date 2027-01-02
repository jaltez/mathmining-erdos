import FormalConjectures.ErdosProblems.«1057»

/-!
# Statement Bridge for Erdős Problem #1057

Verifies by definitional equality (`rfl`) in pinned `FormalConjectures` (commit `9097e2f9`)
that the standalone definitions (`IsCarmichael`, `Erdos1057.carmichaelCounting`) and the
proved proposition of `Erdos1057.erdos_1057_solution` in `lean/Erdos1057Solved.lean`
are definitionally identical to the upstream declarations in
`FormalConjectures.ErdosProblems.«1057»`.
-/

example (n : ℕ) :
    (∀ b ≥ 1, n.Coprime b → n.FermatPsp b) = _root_.IsCarmichael n := rfl

example (x : ℝ) :
    ({n : ℕ | _root_.IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ) =
      Erdos1057.carmichaelCounting x := rfl

example :
    (Filter.Tendsto (fun x : ℝ ↦ Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
      Filter.atTop (nhds 1)) = (type_of% @Erdos1057.erdos_1057) := rfl
