module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.OverFloat
public import CORALean.ContDynamics.LinParamSys.Operations.EndFloat
public import CORALean.ContDynamics.LinearSys.Definitions.ReachFloatOptions
public import CORALean.ContDynamics.LinearSys.Definitions.StepSets
public import CORALean.ContDynamics.Reach.Definitions.InputParams
public import CORALean.ContDynamics.Reach.Operations.Steps

@[expose] public section

/-!
# Reachability with several constant parameters, in floats

CORA's `linParamSys/initReach` and `post` [1] at `'constParam'`: `x' = A x + B u + c` with one
matrix `A` of a matrix zonotope over the whole run. The first set over a step is the hull of the
start set and its image, shifted by the solution of the constant input, with the corrections of
both; the set at its end is the image and the input solution. A later set is the image of the one
before and the input solution. The parameters are kept in common within a step
(`LinParamSys.stepSeriesFloat`), not between the steps.

## Inputs
* `A` – matrix zonotope of the system
* `B` – input matrix, if any
* `c` – offset
* `uTrans` – constant input
* `params` – reachability parameters, the input set around the origin
* `k` – intermediate order
* `options` – reachability options

## Output
* per step the set at its end and the set over it, or none

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The next sets: the images of the two sets and the input solution `P`, reduced. -/
@[step_of LinParamSys.reachConstFloat]
def LinParamSys.step_constNext (S : LinParamSys.StepSeries 𝕋 n) (P : Zonotope (Vec 𝕋 n)) (ρ : ℕ)
    (R : LinearSys.StepSets (Zonotope (Vec 𝕋 n))) : LinearSys.StepSets (Zonotope (Vec 𝕋 n)) :=
  ⟨(Reduce.reduce (Plus.plus (S.endFloat R.Rtp) P) ρ).materialise,
    (Reduce.reduce (Plus.plus (S.endFloat R.Rti) P) ρ).materialise⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The steps `0, …, N - 1` from `X₀` at a constant matrix in `A`, under inputs in `uTrans + U`. -/
def LinParamSys.reachConstFloat (A : Zonotope (Mat 𝕋 n n)) (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n)
    (uTrans : Vec 𝕋 m) (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ)
    (k : ℕ) (options : LinearSys.ReachFloatOptions 𝕋) :
    Option (List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))) := do
  let X₀ := params.X₀                                               -- the paper's symbols
  let r := options.Δt
  let ρ := options.ρ
  let N ← Reach.steps params.tStart params.tFinal (ToRat.toRat r)   -- (tFinal - tStart) / r ∈ ℕ
  -- 1. the series of the step and the input solution
  let S ← LinParamSys.stepSeriesFloat A r k options.η
  let I ← LinParamSys.inputSeriesFloat B c params.U uTrans S.zonoPowers S.intPowers S.rem r
    (MatExp.normUpperBound A.matInterval) ρ
  let P := I.input.materialise
  let trans := I.trans.materialise
  -- 2. the image of the start set, and the segments to it with the constant input
  let Rend := (S.endFloat X₀).materialise
  let over := Plus.plus (S.overFloat X₀ (Plus.plus Rend trans).materialise) I.correction
  let first := Plus.plus (Plus.plus over (Zonotope.mtimes (fun i j => if i = j then neg one
    else zero) trans)) P
  -- 3. the first sets, reduced, and the later ones
  pure (List.iterate (LinParamSys.step_constNext S P ρ)
    ⟨(Reduce.reduce (Plus.plus Rend P) ρ).materialise, (Reduce.reduce first ρ).materialise⟩ N)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
