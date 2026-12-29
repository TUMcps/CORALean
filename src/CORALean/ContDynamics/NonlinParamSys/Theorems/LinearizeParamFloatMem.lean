module

public import CORALean.ContDynamics.NonlinParamSys.Operations.LinearizeParamFloat
public import CORALean.ContDynamics.NonlinParamSys.Theorems.LinearizeSetsFloatMem

@[expose] public section

/-!
# The linearization of a step holds the matrices at every parameter

`linearizeSetsFloat_mem` at the expansion point of the step.

## Inputs
* `prec` – precision of the elementary functions
* `f` – expression trees of the field
* `U` – input set
* `P` – box of the parameters
* `r` – step
* `R` – start set

## Hypotheses
* none

## Conclusion
* at every parameter of the box `[∂f/∂x f]` and `∂f/∂u` at the expansion point lie in the two sets
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinParamSys.linearizeParamFloat_mem {prec : ℕ} {f : Fin n → DynExpr 𝕋}
    {U : Zonotope (Vec 𝕋 m)} {P : Interval (Vec 𝕋 q)} {r : 𝕋}
    {R : Zonotope (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ L ∈ NonlinParamSys.linearizeParamFloat (NonlinearSys.dynModelFloat prec n (m + q) f) U P r R,
      ∀ p ∈ P.toSet, let u := Fin.append (toRealVec U.c) p
        (fun i => Fin.append (fun j : Fin n => ((f i).diff n j).eval (toRealVec L.1) u)
            fun _ : Fin 1 => (f i).eval (toRealVec L.1) u : Mat ℝ n (n + 1)) ∈ L.2.1.toSet ∧
          (fun i j => ((f i).diff n (n + (j : ℕ))).eval (toRealVec L.1) u : Mat ℝ n m)
            ∈ L.2.2.toSet := by -- --- PROOF ---
  intro L hL p hp
  simp only [NonlinParamSys.linearizeParamFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.guard_eq_some',
    Bool.and_eq_true] at hL
  obtain ⟨-, ⟨hD, hDs⟩, rfl⟩ := hL
  -- the joined box holds the parameters and their center
  refine NonlinParamSys.linearizeSetsFloat_mem hD hDs (fun i => ?_) fun i => ?_
  · show toReal (minimum (P.inf i) (P.center i)) ≤ toReal (P.center i)
      ∧ toReal (P.center i) ≤ toReal (maximum (P.sup i) (P.center i))
    rw [toReal_minimum, toReal_maximum]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  · show toReal (minimum (P.inf i) (P.center i)) ≤ p i
      ∧ p i ≤ toReal (maximum (P.sup i) (P.center i))
    rw [toReal_minimum, toReal_maximum]
    exact ⟨min_le_of_left_le (hp i).1, le_max_of_le_left (hp i).2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
