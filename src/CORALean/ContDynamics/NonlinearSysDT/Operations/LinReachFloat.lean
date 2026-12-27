module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinearizeFloat
public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinErrorFloat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Recenter
public import CORALean.Global.StepOf

@[expose] public section

/-!
# One step of a nonlinear discrete-time system, in floats

CORA's `nonlinearSysDT/linReach` in CORA.cpp's order: the field linearized at the centers of the
states and the inputs, the deviations mapped by the Jacobian, the input `B (U - u✱) ⊕ {f(z✱)}`
and the abstraction error added, the sum reduced. The deviations are the sets with their centers at
`0`.

## Inputs
* `fm` – float model with third derivatives
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `U` – the inputs
* `R` – the states

## Output
* the states one step later and the error that was added, none if the model fails
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `A (R - x✱) ⊕ (B (U - u✱) ⊕ {f(x✱, u✱)}) ⊕ E`, reduced to the order `ρ`, and `E`. -/
def NonlinearSysDT.linReachFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m) (κ oe ρ : ℕ)
    (U : Zonotope (Vec 𝕋 m)) (R : Zonotope (Vec 𝕋 n)) :
    Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) :=
  let xs := R.c                                                     -- p.x
  let us := U.c                                                     -- p.u
  let A := (Interval.point (fm.linearizeFloat xs us).1).materialiseMat.inf  -- A, stored
  let B := (Interval.point (fm.linearizeFloat xs us).2).materialiseMat.inf  -- B, stored
  let f₀ := (fm.f (Interval.point xs) (Interval.point us)).materialise      -- f0
  let D := R.recenter                                               -- Rdelta
  let V := U.recenter                                               -- U - p.u
  -- Rtp, the set of the affine system, and the error over the step
  let Rtp := (Zonotope.mtimes A D ⊞ (Zonotope.mtimes B V ⊞ f₀.zonotope.compactZeros)).materialise
  (NonlinearSysDT.linErrorFloat fm κ oe ρ A B xs us D V).map fun E =>
    let E := E.materialise
    (((Rtp ⊞ E).reduceGirard ρ).materialise, E)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
