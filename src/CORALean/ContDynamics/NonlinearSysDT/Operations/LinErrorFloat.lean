module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatThirdModel
public import CORALean.ContDynamics.NonlinearSys.Operations.HessCenterTable
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.CenterMat
public import CORALean.ContSet.Interval.Float.Operations.CubicBox
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.CartProd
public import CORALean.ContSet.Zonotope.Float.Operations.CompactZeros
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.QuadMapTriFiltered
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.Float.BilinUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The abstraction error of one discrete step, in floats

CORA's `priv_linError_mixed_noInt` (tensor order 2) and `priv_linError_thirdOrder` (3), in
CORA.cpp's order and bit for bit its numbers at nearest: the quadratic map of the deviations by half
the middle of the Hessians over the step, with the box of the rest, or that by the Hessians at the
point with the box of the third-order remainder. The boxes are joined with the point, whose segments
the remainder is taken on. `A` and `B` are centers, not the Jacobians, and the Hessians' middles are
rounded: what that leaves joins the box, `0` at nearest where a derivative at a point is a point
(it is not for a square root).

## Inputs
* `fm` – float model with third derivatives
* `κ` – tensor order
* `oe` – order the deviations are reduced to for the quadratic map
* `ρ` – order of the result
* `A` – center of the state Jacobian
* `B` – center of the input Jacobian
* `xs` – state expansion point
* `us` – input expansion point
* `Zx` – the states' deviations from the point
* `Zu` – the inputs' deviations from the point

## Output
* the error, none if the model does not hold on the boxes
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box joined with the origin. -/
@[step_of NonlinearSysDT.linErrorFloat]
def NonlinearSysDT.step_withOrigin {k : ℕ} (I : Interval (Vec 𝕋 k)) : Interval (Vec 𝕋 k) :=
  ⟨fun i => minimum (I.inf i) zero, fun i => maximum (I.sup i) zero⟩

/-- How far a matrix of the box is from its stored center: the radius, and what rounding the center
left. -/
@[step_of NonlinearSysDT.linErrorFloat]
def NonlinearSysDT.step_radMat {k : ℕ} (H : Interval (Mat 𝕋 k k)) : Mat 𝕋 k k := fun a b =>
  addUp (half (subUp (H.sup a b) (H.inf a b)))
    (subUp (half (addUp (H.inf a b) (H.sup a b))) (half (addDown (H.inf a b) (H.sup a b))))

/-- The quadratic part for the Hessian boxes `H`: the image of the deviations `Z` under half the
centers, and the bound `½ |dz|ᵀ rad |dz|` of the rest. -/
@[step_of NonlinearSysDT.linErrorFloat]
def NonlinearSysDT.step_quadratic (H : Fin n → Interval (Mat 𝕋 (n + m) (n + m)))
    (Z : Zonotope (Vec 𝕋 (n + m))) (dz : Vec 𝕋 (n + m)) : Zonotope (Vec 𝕋 n) × Vec 𝕋 n :=
  let Hs := Vector.ofFn fun i => (H i).materialiseMat
  let e := Vector.ofFn fun i => half (bilinUp dz (NonlinearSysDT.step_radMat (Hs.get i)) dz)
  (Z.quadMapTriFiltered fun i a b => half ((Hs.get i).centerMat a b), e.get)

/-- What linearizing at the centers `A`, `B` leaves: `([J] - [A B]) dz`. -/
@[step_of NonlinearSysDT.linErrorFloat]
def NonlinearSysDT.step_slack (Jx : Interval (Mat 𝕋 n n)) (Ju : Interval (Mat 𝕋 n m))
    (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (IHx : Interval (Vec 𝕋 n)) (IHu : Interval (Vec 𝕋 m)) :
    Interval (Vec 𝕋 n) :=
  Interval.plus
    (Interval.mtimesIntervalMat (Interval.matPlus Jx (Interval.point (-A))) IHx)
    (Interval.mtimesIntervalMat (Interval.matPlus Ju (Interval.point (-B))) IHu)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The set holding `f(x, u) - f(z✱) - A (x - x✱) - B (u - u✱)` for the deviations in `Zx`, `Zu`. -/
def NonlinearSysDT.linErrorFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m) (κ oe ρ : ℕ)
    (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (xs : Vec 𝕋 n) (us : Vec 𝕋 m) (Zx : Zonotope (Vec 𝕋 n))
    (Zu : Zonotope (Vec 𝕋 m)) : Option (Zonotope (Vec 𝕋 n)) :=
  -- 1. the boxes of the step relative to the point, and around it
  let IHx := (NonlinearSysDT.step_withOrigin Zx.interval).materialise
  let IHu := (NonlinearSysDT.step_withOrigin Zu.interval).materialise
  let X := (Interval.plus IHx (Interval.point xs)).materialise
  let U := (Interval.plus IHu (Interval.point us)).materialise
  let dz := Fin.append IHx.normMag IHu.normMag
  -- 2. the set the Hessians map
  let Z := ((Zx.reduceGirard oe).cartProd Zu).materialise
  -- 3. the slack of the centers
  let slack := (NonlinearSysDT.step_slack (fm.jacX (Interval.point xs) (Interval.point us))
    (fm.jacU (Interval.point xs) (Interval.point us)) A B IHx IHu).materialise
  if fm.dom (Interval.point xs) (Interval.point us) then
    if κ = 3 then
      -- 4. the third order: the Hessians at the point, the remainder as a box
      (fm.third X U).map fun T =>
        let Q := NonlinearSysDT.step_quadratic
          (fm.hess (Interval.point xs) (Interval.point us)) Z dz
        let box := (Interval.cubicBox T (Interval.append IHx IHu)).plus (slack.plus ⟨-Q.2, Q.2⟩)
        (Q.1 ⊞ box.materialise.zonotope.compactZeros).materialise.reduceGirard ρ
    else if fm.dom X U then
      -- 5. the second order: the Hessians over the boxes
      let Q := NonlinearSysDT.step_quadratic (fm.hess X U) Z dz
      let box := (slack.plus ⟨-Q.2, Q.2⟩).materialise
      some ((Q.1 ⊞ box.zonotope.compactZeros).materialise.reduceGirard ρ)
    else none
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
