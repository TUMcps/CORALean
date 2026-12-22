module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.Global.Float.BilinUp

@[expose] public section

/-!
# The abstraction error from a Hessian enclosure

CORA's `priv_abstrerr_lin` at `tensorOrder = 2`, in `𝕋`: with `dz` bounding `|z - z✱|` over
`X × U` and `H_` the entrywise magnitude of the Hessian box there, the second-order remainder
lies in `[-l, l]`, `lᵢ = 0.5 * dz' * H_ᵢ * dz`. `A` and `B` are the centers the float run
linearizes with, not the Jacobian itself, so the first-order slack
`([J(z✱)] - A)(X - x✱) ⊕ ([J_u(z✱)] - B)(U - u✱)` is added, with the Jacobian box taken at the
point. This is the box `slopeRemainder` replaces when no Hessian is known: second order in the
deviation from `z✱` where that one is first.

## Inputs
* `fm` – float Hessian model
* `A` – center of the state Jacobian
* `B` – center of the input Jacobian
* `xs` – state expansion point
* `us` – input expansion point
* `X` – state box
* `U` – input box

## Output
* the interval enclosing the linearization remainder
-/

-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   21-December-2026
-- Reviewed:      19-October-2026 (Tobias Ladner)


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `([J_x(z✱)] - A)(X - x✱) ⊕ ([J_u(z✱)] - B)(U - u✱) ⊕ [-l, l]`, `lᵢ = ½ dzᵀ |Hᵢ| dz`,
the Hessian box taken over `X × U`. -/
def NonlinearSys.FloatHessModel.hessRemainder (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (xs : Vec 𝕋 n) (us : Vec 𝕋 m) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) : Interval (Vec 𝕋 n) :=
  let X := X.materialise; let U := U.materialise                    -- the boxes, stored
  let Jx := fm.jacX (Interval.point xs) (Interval.point us)          -- [∂f/∂x (z✱)]
  let Ju := fm.jacU (Interval.point xs) (Interval.point us)          -- [∂f/∂u (z✱)]
  let ΔJx := Interval.matPlus Jx (Interval.point (-A))  -- [∂f/∂x (z✱)] - A
  let ΔJu := Interval.matPlus Ju (Interval.point (-B))  -- [∂f/∂u (z✱)] - B
  let IHx := Interval.plus X (Interval.point (-xs))   -- IHx = X - x✱
  let IHu := Interval.plus U (Interval.point (-us))   -- IHu = U - u✱
  let dz : Vec 𝕋 (n + m) := Fin.append IHx.normMag IHu.normMag       -- dz = [dx; du]
  let H := (Vector.ofFn (fm.hess X U)).get                          -- H = hessian(totalInt), stored
  let Habs := fun i j k => maximum (absolute ((H i).inf j k)) (absolute ((H i).sup j k))
  let l : Vec 𝕋 n := fun i => half (bilinUp dz (Habs i) dz)          -- 0.5 * dz' * H_ * dz
  (Interval.plus (Interval.plus (Interval.mtimesIntervalMat ΔJx IHx)
    (Interval.mtimesIntervalMat ΔJu IHu)) ⟨-l, l⟩).materialise

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
