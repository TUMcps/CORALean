module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat
public import CORALean.ContDynamics.LinParamSys.Operations.Basic
public import CORALean.ContDynamics.LinParamSys.Operations.OverFloat
public import CORALean.ContDynamics.LinParamSys.Operations.EndFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ExtendMatFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputFloat
public import CORALean.ContSet.Zonotope.Float.Operations.Project

@[expose] public section

/-!
# The first step with a constant input that shares the parameters, in floats

CORA's `linParamSys/initReach_inputDependence` [1]: `x' = A(p) x + u(p) + v(t)` over one step at
constant parameters `p`, generator `i` of `u` with the parameter of generator `i` of `A`. In the
coordinates `(x, 1)` the constant input is a column of the matrix, so that the whole series is
dependent, not only its first two orders as in CORA. The center of the inputs `v` is constant too
and joins `u`: CORA's step misses the start of a run whose inputs do not hold the origin.

## Inputs
* `A` – matrix zonotope of the system
* `uc` – center of the constant input
* `uG` – its generators, one for each generator of `A`
* `V` – input set in the state space
* `R` – start set
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `ρ` – zonotope order

## Output
* the states over the step and at its end, or none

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states over the first step and at its end from `R` under `u(p) + v(t)`. -/
def LinParamSys.initReachInputDependenceFloat (A : Zonotope (Mat 𝕋 n n)) (uc : Vec 𝕋 n)
    (uG : Fin A.h → Vec 𝕋 n) (V R : Zonotope (Vec 𝕋 n)) (r : 𝕋) (k η ρ : ℕ) :
    Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) := do
  let join := fun (M : Mat 𝕋 n n) (v : Vec 𝕋 n) =>
    (fun i => Fin.append (M i) fun _ : Fin 1 => v i : Mat 𝕋 n (n + 1))
  -- 1. the matrices `[A(p) u(p)]`, the center of the inputs in `u`, and their series
  let G := fun i => join (A.G i) (uG i)
  let Au := Zonotope.ofEntryBoundsMat (join A.c fun i => addDown (uc i) (V.c i))
    (join A.c fun i => addUp (uc i) (V.c i)) G G
    ⟨join A.I_error.inf fun _ => zero, join A.I_error.sup fun _ => zero⟩
  let M := (LinParamSys.extendMatFloat Au).materialiseMat
  let S ← LinParamSys.stepSeriesFloat M r k η
  -- 2. the states without the inputs `v`
  let Z := (LinParamSys.extendFloat R one).materialise
  let last := (S.endFloat Z).materialise
  let states := fun Y : Zonotope (Vec 𝕋 (n + 1)) => Y.project (Fin.castAdd 1)
  -- 3. what the inputs around their center add
  let input ← S.inputFloat (MatExp.normUpperBound M.matInterval) r
    (LinParamSys.extendFloat (Recenter.recenter V) zero)
  -- 4. the sets, reduced
  let close := fun Y : Zonotope (Vec 𝕋 (n + 1)) =>
    Reduce.reduce (Plus.plus (states Y) (states input)) ρ
  pure (close (S.overFloat Z last), close last)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
