module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprWithin
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprAtoms

@[expose] public section

/-!
# The operations that are not multiplied out are parts of the expression

Each is the expression itself or one below it.

## Inputs
* `n` – number of states
* `m` – number of inputs
* `f` – the expression

## Hypotheses
* none

## Conclusion
* the operations are among the parts
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Before the repeated ones are left out. -/
private theorem DynExpr.aux_collect (f : DynExpr 𝕋) : -- --- CONCL ---
    ∀ a ∈ step_collect n m f, a ∈ f.parts := by -- --- PROOF ---
  induction f with
  | zero | one | const | x | u => simp [step_collect, isAtom]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [step_collect, isAtom, Bool.false_eq_true, if_false, List.mem_append]
    rintro c (h | h) <;> rw [parts]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha c h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihb c h))
  -- itself, or in the dividend
  | div a b iha ihb =>
    unfold step_collect
    split_ifs
    · simp [parts]
    · intro c h
      rw [parts]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha c h))
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha | pow a k iha =>
    unfold step_collect
    split_ifs
    · simp [parts]
    · first
      | (simp; done)
      | (intro c h; rw [parts]; exact List.mem_cons_of_mem _ (iha c h))


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.atoms_parts (n m : ℕ) (f : DynExpr 𝕋) : -- --- CONCL ---
    ∀ a ∈ f.atoms n m, a ∈ f.parts := by -- --- PROOF ---
  have key : ∀ l acc : List (DynExpr 𝕋), ∀ a ∈ l.foldl (fun l a =>
      if l.any (·.same a) then l else l ++ [a]) acc, a ∈ acc ∨ a ∈ l := fun l => by
    induction l with
    | nil => simp
    | cons b l ih =>
      intro acc a ha
      rw [List.foldl_cons] at ha
      rcases ih _ a ha with h | h
      -- the next one is left out or put last
      · split_ifs at h
        · exact Or.inl h
        · exact (List.mem_append.mp h).imp id fun h => by simp [List.mem_singleton.mp h]
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact fun a ha => aux_collect f a ((key _ [] a ha).resolve_left (by simp))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
