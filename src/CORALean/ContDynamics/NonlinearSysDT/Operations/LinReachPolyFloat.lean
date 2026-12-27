module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinearizeFloat
public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinErrorFloat
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.PolyZonotope.Float.Instances
public import CORALean.ContSet.PolyZonotope.Float.Operations.Mtimes
public import CORALean.ContSet.PolyZonotope.Float.Operations.OfZonotope
public import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceCora
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Recenter
public import CORALean.Global.StepOf

@[expose] public section

/-!
# One step of a nonlinear discrete-time system from a polynomial zonotope, in floats

`linReachFloat` with the states a polynomial zonotope, CORA's `nonlinearSysDT/linReach` at
`'poly'` sets in CORA.cpp's order: the states keep their dependent factors through the linear map,
the input and the error join the independent generators, and the error is taken over the zonotope
enclosure of the deviations.

## Inputs
* `fm` – float model with third derivatives
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the reachable sets
* `order` – the order of equal exponent columns (CORA's hash order)
* `U` – the inputs
* `R` – the states

## Output
* the states one step later, the indices of the dependent generators kept, and the error, or none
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
def NonlinearSysDT.linReachPolyFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m) (κ oe ρ : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (U : Zonotope (Vec 𝕋 m)) (R : PolyZonotope (Vec 𝕋 n)) :
    Option ((PolyZonotope (Vec 𝕋 n) × List ℕ) × Zonotope (Vec 𝕋 n)) :=
  let xs := R.c                                                     -- p.x
  let us := U.c                                                     -- p.u
  let A := (Interval.point (fm.linearizeFloat xs us).1).materialiseMat.inf  -- A, stored
  let B := (Interval.point (fm.linearizeFloat xs us).2).materialiseMat.inf  -- B, stored
  let f₀ := (fm.f (Interval.point xs) (Interval.point us)).materialise      -- f0
  let D := (R ⊞ (Zonotope.pointIn (Interval.point (-xs))).ofIndep).materialise         -- Rdelta
  let V := U.recenter                                               -- U - p.u
  -- Rtp, the set of the affine system, and the error over the step
  let W := (Zonotope.mtimes B V ⊞ f₀.zonotope.compactZeros).materialise
  let Rtp := (PolyZonotope.mtimes A D ⊞ W.ofIndep).materialise
  (NonlinearSysDT.linErrorFloat fm κ oe ρ A B xs us D.zonotopeFold.materialise V).map fun E =>
    let E := E.materialise
    let S := (Rtp ⊞ E.ofIndep).materialise.reduceCora ρ order
    ((S.1.materialise, S.2), E)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
