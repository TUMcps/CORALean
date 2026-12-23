module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyFloat
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.NonzeroIndepGens
public import CORALean.ContSet.PolyZonotope.Float.Operations.Project
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A neural-network-controlled nonlinear plant, reached on polynomial zonotopes

`reachClosedLoopFloat` with polynomial zonotopes, as CORA.cpp's `NeurNetContrSys::reach`: each
control period joins the state set with the network's image (`jt`), runs one `linReachPolyFloat` of
the augmented plant per step size of the period, each handing its abstraction error to the next, the
first guessing from zero, and projects the sets to the plant's states in the constructor's normal
form; the next period starts from the last end set. The step sizes are given per period, so that
they can add up to it and to the horizon exactly (`Reach.periods`). `none` is returned where `jt` or
a step fails.

## Inputs
* `fm` – float Hessian model of the augmented plant
* `jt` – joint enclosure of a state and the network's output
* `U_ext` – external input zonotope
* `η` – Taylor order
* `ρ` – zonotope order
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound of each step's loop
* `order` – the order of equal exponent columns (CORA's hash order)
* `tensor3` – `errorOrder` and `intermediateOrder` of tensor order 3, none for tensor order 2

## Output
* the sets over and at the end of every step, a list per control period, or none

## References
* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sets of one loop step per step size from `R`, each guessing from the last one's error `err`:
over the step and at its end, both reduced; or `none` if one of them fails. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat]
def NonlinearSys.FloatHessModel.step_periodPolyFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (η ρ : ℕ) (enlarge : 𝕋) (fuel : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (tensor3 : Option (ℕ × ℕ)) :
    List 𝕋 → PolyZonotope (Vec 𝕋 n) → Vec 𝕋 n →
      Option (List (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n)))
  | [], _, _ => some []
  | Δt :: Δts, R, err => do
    -- the sets of the step with its error, then both reduced to order `ρ`
    let S ← fm.linReachPolyFloat U { Δt := Δt, η := η, ρ := ρ } enlarge fuel R err none
      order tensor3
    let Rt := S.2.2.1.materialise
    let rest ← fm.step_periodPolyFloat U η ρ enlarge fuel order tensor3 Δts Rt S.1.2.2
    pure ((S.2.1.1.materialise, Rt) :: rest)

/-- A set of the augmented system as one of the plant's states, in the constructor's form. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat]
def step_plantStatesPoly (order : ℕ → Array (Array ℕ) → Array ℕ)
    (P : PolyZonotope (Vec 𝕋 (n + m))) : PolyZonotope (Vec 𝕋 n) :=
  ((P.project (Fin.castAdd m)).construct order).nonzeroIndepGens.materialise

/-- The set at the end of a period, the last step's end set; the start set `X` of no steps. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat]
def step_periodEndPoly (X : PolyZonotope (Vec 𝕋 n))
    (W : List (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n))) : PolyZonotope (Vec 𝕋 n) :=
  (W.getLast?.map (·.2)).getD X


-- =====================================  MAIN DEFINITION  ====================================== --

/-- [1, Alg. 2] over the control periods of the steps `Δtss` from a state set, at the augmented
plant `fm` of `n` states and `m` network outputs: the plant's sets of every step, period by period,
or `none`. -/
def NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat
    (fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e)
    (jt : PolyZonotope (Vec 𝕋 n) → Option (PolyZonotope (Vec 𝕋 (n + m))))
    (U_ext : Zonotope (Vec 𝕋 e)) (η ρ : ℕ) (enlarge : 𝕋) (fuel : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (tensor3 : Option (ℕ × ℕ)) :
    List (List 𝕋) → PolyZonotope (Vec 𝕋 n) →
      Option (List (List (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n))))
  | [], _ => some []
  | Δts :: Δtss, X => do
    -- 3-4. the joint set of `X` and the network's image `Y`, `R̂(tᵢ) ← R(tᵢ) × Y`
    let J ← jt X
    -- 6. `R̂(tᵢ₊₁)` by the reachable-set step, one loop step per step size
    let Ŵ ← fm.step_periodPolyFloat U_ext η ρ enlarge fuel order tensor3 Δts J (fun _ => zero)
    -- 7. project back, `R(tᵢ₊₁) ← proj(R̂(tᵢ₊₁))`
    let W := Ŵ.map fun S => (step_plantStatesPoly order S.1, step_plantStatesPoly order S.2)
    -- the periods after it, from the set at its end
    let rest ← fm.reachClosedLoopPolyFloat jt U_ext η ρ enlarge fuel order tensor3 Δtss
      (step_periodEndPoly X W)
    pure (W :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
