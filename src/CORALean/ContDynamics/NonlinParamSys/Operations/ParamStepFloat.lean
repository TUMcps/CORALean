module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContDynamics.LinParamSys.Operations.Basic
public import CORALean.ContDynamics.LinParamSys.Operations.OverFloat
public import CORALean.ContDynamics.LinParamSys.Operations.EndFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ExtendMatFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputFloat
public import CORALean.ContDynamics.NonlinParamSys.Operations.LinearizeParamFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Zonotope.Float.Operations.Project

@[expose] public section

/-!
# One step of a nonlinear system with uncertain constant parameters

CORA's `linReach` of a `nonlinParamSys` with an interval of parameters [1], with the corrected
linearization: `x - x✱` runs in the linear system of the matrices `[∂f/∂x f]` over the parameters,
whose constant input `f(x✱, u✱, p)` shares them, under the inputs `∂f/∂u (U - u✱)` and the Lagrange
remainder. CORA's loop guesses the remainder as `1.1` times that of the last step, runs the linear
step with it and bounds the remainder over the set that results, until the guess holds.

## Inputs
* `fm` – float Hessian model of `f(x, (u, p))`
* `U` – input zonotope
* `P` – parameter box
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound
* `R` – start set
* `err` – the last step's error

## Output
* the states over the step and at its end, and the error, or none if the loop or a bound fails

## References

* [1] [M. Althoff, O. Stursberg and M. Buss. "Reachability Analysis of Nonlinear Systems with
      Uncertain Parameters using Conservative Linearization". Proceedings of the IEEE Conference on
      Decision and Control,
      2008.](../../../../../references/2008/althoff-cdc-conservative-linearization.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A bound of `|zᵀ M z|` for `|z| ≤ dz`, `|M| ≤ H`: `(dzᵀ H) dz`, both sums from the first term. -/
@[step_of NonlinParamSys.paramStepFloat]
def NonlinParamSys.step_quadraticUp {d : ℕ} (dz : Vec 𝕋 d) (H : Mat 𝕋 d d) : 𝕋 :=
  (List.finRange d).foldl (fun s l => addUp s (mulUp ((List.finRange d).foldl
    (fun s j => addUp s (mulUp (dz j) (H j l))) zero) (dz l))) zero

/-- The remainder over the states `xs + Z`, `Z` joined with the origin, the inputs `U` and the
parameters `P`: `½ dzᵀ |H| dz`; none where the model does not hold on the boxes. -/
@[step_of NonlinParamSys.paramStepFloat]
def NonlinParamSys.step_remainder (fm : NonlinearSys.FloatHessModel 𝕋 n (m + q)) (xs : Vec 𝕋 n)
    (U : Zonotope (Vec 𝕋 m)) (P : Interval (Vec 𝕋 q)) (Z : Interval (Vec 𝕋 n)) :
    Option (Vec 𝕋 n) :=
  let Z₀ : Interval (Vec 𝕋 n) := ⟨fun i => minimum (Z.inf i) zero, fun i => maximum (Z.sup i) zero⟩
  let X := (Interval.plus Z₀ (Interval.point xs)).materialise
  let Ub := U.interval
  let U' : Interval (Vec 𝕋 m) :=                                    -- U's box, holding u✱ too
    ⟨fun i => minimum (Ub.inf i) (U.c i), fun i => maximum (Ub.sup i) (U.c i)⟩
  let V := (Interval.append U' P).materialise
  let dz : Vec 𝕋 (n + (m + q)) := (Interval.point (Fin.append Z₀.normMag
    (Fin.append (Recenter.recenter U).interval.normMag fun _ => zero))).materialise.inf
  let H := Vector.ofFn (fm.hess X V)
  let Habs := fun i j l => maximum (absolute ((H.get i).inf j l)) (absolute ((H.get i).sup j l))
  if fm.dom X V then
    some (Interval.point fun i => half (step_quadraticUp dz (Habs i))).materialise.inf
  else none

/-- The loop: the remainder over the set of a guess `1.1 err` that holds it, and what the inputs and
that remainder add to the step; `added` is the linear step's part of an input in `[-e, e]`. -/
@[step_of NonlinParamSys.paramStepFloat]
def NonlinParamSys.step_errorLoop (added : Vec 𝕋 n → Option (Zonotope (Vec 𝕋 n)))
    (remainder : Interval (Vec 𝕋 n) → Option (Vec 𝕋 n)) (over : Zonotope (Vec 𝕋 n))
    (enlarge : 𝕋) : ℕ → Vec 𝕋 n → Option (Vec 𝕋 n)
  | 0, _ => none
  | fuel + 1, err => do
    let guess := (Interval.point fun i => mulUp enlarge (err i)).materialise.inf
    let l ← remainder (Plus.plus over (← added guess)).interval
    if ∀ i, le (l i) (guess i) = true then pure l
    else step_errorLoop added remainder over enlarge fuel l


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states over a step and at its end from `R`, for every constant parameter in `P`, and the
linearization error. -/
def NonlinParamSys.paramStepFloat (fm : NonlinearSys.FloatHessModel 𝕋 n (m + q))
    (U : Zonotope (Vec 𝕋 m)) (P : Interval (Vec 𝕋 q)) (r : 𝕋) (k η : ℕ) (enlarge : 𝕋) (fuel : ℕ)
    (R : Zonotope (Vec 𝕋 n)) (err : Vec 𝕋 n) :
    Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n) := do
  -- 1. the linearization over the parameters, and the series of its extended matrices
  let (xs, L) ← NonlinParamSys.linearizeParamFloat fm U P r R
  let A := (LinParamSys.extendMatFloat L.1).materialiseMat
  let S ← LinParamSys.stepSeriesFloat A r k η
  -- 2. the states relative to `x✱` without inputs, over the step and at its end
  let neg' : Zonotope (Vec 𝕋 n) := Zonotope.point (-xs)
  let Z := (LinParamSys.extendFloat (Plus.plus R neg') one).materialise
  let last := (S.endFloat Z).materialise
  let states := fun Y : Zonotope (Vec 𝕋 (n + 1)) => Y.project (Fin.castAdd 1)
  let over := (states (S.overFloat Z last)).materialise
  -- 3. the inputs with the remainder, guessed until it holds
  let W := (LinParamSys.matZonoTimesFloat L.2 (Recenter.recenter U)).materialise
  let norm := MatExp.normUpperBound A.matInterval
  let added := fun e : Vec 𝕋 n => (S.inputFloat norm r (LinParamSys.extendFloat
    (Plus.plus W (⟨-e, e⟩ : Interval (Vec 𝕋 n)).zonotope) zero)).map states
  let l ← NonlinParamSys.step_errorLoop added (NonlinParamSys.step_remainder fm xs U P) over
    enlarge fuel err
  let E ← added l
  -- 4. the sets around `x✱`
  let back := fun Y : Zonotope (Vec 𝕋 n) => Plus.plus (Plus.plus Y E) (Zonotope.point xs)
  pure (back over, back (states last), l)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
