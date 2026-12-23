module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A float model in new coordinates

From a model of `f(z, u)` the model of `f'(v, u) = L f(z✱ + T (v - v✱), u)`, for any float matrices
`L`, `T` and points `z✱`, `v✱`. The boxes are the images under the affine map, rounded outward, and
the derivatives those of the chain rule: `L J T`, `L J_u`, and for component `i` the Hessian
`T̂ᵀ (∑ₖ L i k Hₖ) T̂` with `T̂` the matrix `T` and an identity on the inputs. Since a model expands
its field at stored points only, the one point box accepted is `v✱` itself, whose image is `z✱`.

## Inputs
* `fm` – float model with Hessians
* `L` – matrix applied to the field
* `T` – matrix of the change of coordinates
* `zs` – point of the old coordinates
* `vs` – point of the new coordinates mapped to it

## Output
* the model in the new coordinates
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether a box holds no other point than `vs`. -/
@[step_of NonlinearSys.FloatHessModel.affinePullback]
def NonlinearSys.step_pullAt (vs : Vec 𝕋 n) (V : Interval (Vec 𝕋 n)) : Bool :=
  (∀ i, le (vs i) (V.inf i) = true ∧ le (V.sup i) (vs i) = true : Bool)

/-- The box of `z✱ + T (v - v✱)`, `v ∈ V`: the point `z✱` itself at `v✱`. -/
@[step_of NonlinearSys.FloatHessModel.affinePullback]
def NonlinearSys.step_pullBox (T : Mat 𝕋 n n) (zs vs : Vec 𝕋 n) (V : Interval (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  if NonlinearSys.step_pullAt vs V = true then Interval.point zs else
  (Interval.plus (Interval.point zs) (Interval.mtimesIntervalMat (Interval.point T)
    (Interval.plus V (Interval.point (-vs))).materialise)).materialise

/-- `T` on the states and the identity on the inputs. -/
@[step_of NonlinearSys.FloatHessModel.affinePullback]
def NonlinearSys.step_pullHat (T : Mat 𝕋 n n) : Mat 𝕋 (n + m) (n + m) := fun a b =>
  Fin.addCases (fun i => Fin.addCases (fun j => T i j) (fun _ => zero) b)
    (fun i => Fin.addCases (fun _ => zero) (fun j => if i = j then one else zero) b) a

/-- `∑ₖ l k Hₖ`, entry by entry. -/
@[step_of NonlinearSys.FloatHessModel.affinePullback]
def NonlinearSys.step_pullSum {k : ℕ} (l : Vec 𝕋 n) (H : Fin n → Interval (Mat 𝕋 k k)) :
    Interval (Mat 𝕋 k k) :=
  ⟨fun a b => sumDown fun j => Interval.mulLo (l j) (l j) ((H j).inf a b) ((H j).sup a b),
    fun a b => sumUp fun j => Interval.mulHi (l j) (l j) ((H j).inf a b) ((H j).sup a b)⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The model of `f'(v, u) = L f(zs + T (v - vs), u)`. -/
def NonlinearSys.FloatHessModel.affinePullback (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (L T : Mat 𝕋 n n) (zs vs : Vec 𝕋 n) : NonlinearSys.FloatHessModel 𝕋 n m where
  f V U := Interval.mtimesIntervalMat (Interval.point L)            -- L f(z, u)
    (fm.f (NonlinearSys.step_pullBox T zs vs V) U).materialise
  jacX V U := Interval.matMul (Interval.matMul (Interval.point L)   -- (L J) T
    (fm.jacX (NonlinearSys.step_pullBox T zs vs V) U).materialiseMat).materialiseMat
      (Interval.point T)
  jacU V U := Interval.matMul (Interval.point L)                    -- L J_u
    (fm.jacU (NonlinearSys.step_pullBox T zs vs V) U).materialiseMat
  hess V U :=
    let Z := NonlinearSys.step_pullBox T zs vs V
    let H := (Vector.ofFn fun k => (fm.hess Z U k).materialiseMat).get  -- the Hessians, stored
    let That := (Interval.point (NonlinearSys.step_pullHat (m := m) T)).materialiseMat
    let ThatT := (Interval.point fun a b => NonlinearSys.step_pullHat (m := m) T b a).materialiseMat
    (Vector.ofFn fun i => (Interval.matMul (Interval.matMul ThatT   -- (T̂ᵀ ∑ₖ L i k Hₖ) T̂, stored
      (NonlinearSys.step_pullSum (L i) H).materialiseMat).materialiseMat That).materialiseMat).get
  dom V U := (NonlinearSys.step_pullAt vs V ||
    (∃ i, ltStrict (V.inf i) (V.sup i) = true : Bool)) &&
    fm.dom (NonlinearSys.step_pullBox T zs vs V) U

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
