module

public import CORALean.ContSet.LevelSet.Float.Operations.Lift
public import CORALean.Global.ExprSubstituteFloatEval

@[expose] public section

/-!
# The lift of a level set is exact

A point meets the lifted constraints exactly if its coordinates `dims` meet those of the set.

## Inputs
* `n` – number of coordinates of the set
* `N` – number of coordinates of the space
* `L` – a level set of expressions
* `dims` – the new number of each coordinate
* `L'` – the lifted set

## Hypotheses
* `hL` – the lift succeeds: every variable of the trees is one of the `n`

## Conclusion
* the lifted set is the preimage under the choice of the coordinates
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprLevelSet.lift_exact {n N : ℕ} (L : ExprLevelSet 𝕋) (dims : Fin n → Fin N)
    {L' : ExprLevelSet 𝕋}
    (hL : L.lift (List.ofFn fun i => (dims i).val) = .ok L') : -- --- CONCL ---
    L'.toSet N = {x | (fun i => x (dims i)) ∈ L.toSet n} := by -- --- PROOF ---
  -- the lifted constraints
  set D := List.ofFn fun i => (dims i).val with hD
  obtain ⟨cs, hcs, rfl⟩ : ∃ cs, L.constraints.mapM (step_rename D) = .ok cs ∧ L' = ⟨cs⟩ := by
    unfold lift at hL
    cases h : L.constraints.mapM (step_rename D) with
    | error e => rw [h] at hL; cases hL
    | ok cs => rw [h] at hL; cases hL; exact ⟨cs, rfl, rfl⟩
  -- a renamed constraint holds where the constraint does at the chosen coordinates
  have hv : ∀ (x : Vec ℝ N) (c d : ExprData 𝕋 × Real.CompOp), step_rename D c = .ok d →
      (d.2.holds (d.1.eval (env x)) ↔ c.2.holds (c.1.eval (env fun i => x (dims i)))) := by
    intro x c d h
    unfold step_rename at h
    cases h1 : c.1.substituteFloat (D.map .var) with
    | error e => rw [h1] at h; cases h
    | ok g =>
      rw [h1] at h
      cases h
      rw [ExprData.eval_substituteFloat _ _ h1]
      refine iff_of_eq (congrArg c.2.holds (congrArg (c.1.eval ·) (funext fun i => ?_)))
      by_cases hi : i < n
      · simp [env, hi, hD, ExprData.eval]
      · simp [env, hi, hD]
  -- constraint by constraint
  have key : ∀ l cs : List (ExprData 𝕋 × Real.CompOp), l.mapM (step_rename D) = .ok cs →
      ∀ x : Vec ℝ N, (∀ c ∈ cs, c.2.holds (c.1.eval (env x))) ↔
        ∀ c ∈ l, c.2.holds (c.1.eval (env fun i => x (dims i))) := by
    intro l
    induction l with
    | nil =>
      intro cs h x
      cases h
      simp
    | cons c l ih =>
      intro cs h x
      rw [List.mapM_cons] at h
      -- the first tree, then the others
      cases h1 : step_rename D c with
      | error e => rw [h1] at h; cases h
      | ok d =>
        rw [h1] at h
        cases h2 : l.mapM (step_rename D) with
        | error e => rw [h2] at h; cases h
        | ok l' =>
          rw [h2] at h
          cases h
          rw [List.forall_mem_cons, List.forall_mem_cons]
          exact and_congr (hv x c d h1) (ih l' h2 x)
  ext x
  exact key _ cs hcs x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
