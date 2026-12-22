module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatModel
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.Point

@[expose] public section

/-!
# The run-time domain check of one linearization

What every linearizing step asks before it reads the model: whether the model holds
(`FloatModel.dom`) at the expansion point `z✱ = (x✱, center(U))`, where `f(z✱)` and the Jacobian are
read, and over the box of the step's states joined with `x✱` times the box of the inputs joined with
`center(U)`, where the remainder is bounded. A step fails where it does not. For a model of total
functions it is `true`.

## Inputs
* `fm` – float model
* `Ω` – box of the states of the step
* `xs` – expansion point of the state
* `U` – input zonotope

## Output
* whether the model holds on both boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model holds at `z✱` and over `Ω × U`, both joined with `z✱`. -/
def NonlinearSys.FloatModel.domHull (fm : NonlinearSys.FloatModel 𝕋 n m) (Ω : Interval (Vec 𝕋 n))
    (xs : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m)) : Bool :=
  let us := U.c                                                     -- p.u
  let X : Interval (Vec 𝕋 n) :=                                     -- Ω, holding p.x too
    ⟨fun i => minimum (Ω.inf i) (xs i), fun i => maximum (Ω.sup i) (xs i)⟩
  let U' : Interval (Vec 𝕋 m) :=                                    -- U's box, holding p.u too
    ⟨fun i => minimum (U.interval.inf i) (us i), fun i => maximum (U.interval.sup i) (us i)⟩
  fm.dom (Interval.point xs) (Interval.point us) && fm.dom X U'

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
