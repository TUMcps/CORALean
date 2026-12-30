module

public import CORALean.Specification.OnlineAnalyzerNode.Operations.Basic
public import CORALean.Specification.OnlineAnalyzerNode.Operations.GetAllPropFloat

@[expose] public section

/-!
# A new parent has taken nothing

After `addParent` the node counts no time as propagated to all its parents, so `setPropagated` and
`propagate` drop nothing that the new parent has not taken; and there is still one interval per
parent.

## Inputs
* `eps` – machine epsilon
* `n` – node
* `parent` – index of the new parent

## Hypotheses
* `h` – one propagated interval per parent

## Conclusion
* one interval per parent, and `getAllProp` is the one of a node whose parents took nothing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {A : Type}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An empty interval in the list ends the loop of `getAllProp` at the bound `0`. -/
private theorem aux_bound_of_empty (eps : 𝕋) (l : List (STLInterval 𝕋))
    (st : WithTop 𝕋 × Bool) (h : STLInterval.empty ∈ l) : -- --- CONCL ---
    OnlineAnalyzerNode.step_propBoundFloat eps l st =
      (((0 : 𝕋) : WithTop 𝕋), false) := by -- --- PROOF ---
  induction l generalizing st with
  | nil => simp at h
  | cons p rest ih =>
    cases p with
    | empty => rfl
    | nonempty l u lc rc hl hu he =>
      have hr : STLInterval.empty ∈ rest := by
        rcases List.mem_cons.mp h with h | h
        · cases h
        · exact h
      simp only [OnlineAnalyzerNode.step_propBoundFloat]
      split_ifs <;> exact ih _ hr


-- =======================================  MAIN THEOREM  ======================================= --

/-- A new parent has taken nothing: nothing counts as propagated to all parents. -/
theorem OnlineAnalyzerNode.getAllPropFloat_addParent (eps : 𝕋) (n : OnlineAnalyzerNode 𝕋 A)
    (parent : ℕ) (h : n.prop.length = n.parents.length) : -- --- CONCL ---
    (n.addParent parent).prop.length = (n.addParent parent).parents.length ∧
      (n.addParent parent).getAllPropFloat eps =
        ({ n with prop := [.empty] } :
          OnlineAnalyzerNode 𝕋 A).getAllPropFloat eps := by -- --- PROOF ---
  refine ⟨by simp [OnlineAnalyzerNode.addParent, h], ?_⟩
  have h₁ := aux_bound_of_empty eps (n.addParent parent).prop (⊤, true)
    (by simp [OnlineAnalyzerNode.addParent])
  have h₂ := aux_bound_of_empty (𝕋 := 𝕋) eps [.empty] (⊤, true) (by simp)
  simp only [OnlineAnalyzerNode.getAllPropFloat, h₁, h₂]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
