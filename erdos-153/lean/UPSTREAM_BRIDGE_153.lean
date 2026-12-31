import FormalConjectures.ErdosProblems.«153»

/-!
# Upstream bridge check for Erdős Problem #153

This file imports the *genuine* upstream module `FormalConjectures/ErdosProblems/153.lean`
(google-deepmind/formal-conjectures, commit `9097e2f9`) and checks by `rfl` that the upstream
constant `Erdos153.f` (and `IsSidon`) is *definitionally equal* to the verbatim copy
`Erdos153Upstream.f` of Section 6 in `lean/Erdos153.lean`. Section 6 of that file then proves
`Erdos153Upstream.f = Erdos153Quantitative.f`, so every theorem there is a statement about the
exact upstream constant. Reproduce with `bash verify/check_upstream_bridge.sh`.
-/

open scoped Pointwise Classical
open Finset Filter

namespace Erdos153Upstream

/-- Verbatim copy of the upstream `_root_.IsSidon` from
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` at `α = ℕ`. -/
def IsSidon (A : Set ℕ) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- Verbatim copy of `Erdos153.f` (only the namespace changed). -/
noncomputable def f (n : ℕ) : ℝ := ⨅ A : {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)},
  let s := (A.1 + A).orderIsoOfFin rfl
  (∑ i : Set.Ico 1 ((A.1 + A).card), (s ⟨i, i.2.2⟩ - s ⟨i - 1, by grind⟩) ^ 2 : ℝ) / ((A.1 + A).card : ℝ)

/-- The verbatim copy of `IsSidon` is the upstream predicate. -/
theorem isSidon_eq : IsSidon = _root_.IsSidon (α := ℕ) := rfl

/-- The verbatim copy of `f` is the genuine upstream `Erdos153.f`. -/
theorem f_eq : f = Erdos153.f := rfl

end Erdos153Upstream

#print axioms Erdos153Upstream.isSidon_eq
#print axioms Erdos153Upstream.f_eq
#print axioms Erdos153.f
