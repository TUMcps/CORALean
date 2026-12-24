module

public import CORALean.ContDynamics.NonlinearARX.Definitions.WindowMaps
public import CORALean.ContDynamics.NonlinearARX.Operations.Feed
public import CORALean.ContDynamics.NonlinearARX.Operations.WindowTrees
public import CORALean.ContDynamics.NonlinearSysDT.Operations.FloatJacModelOfDynExpr
public import CORALean.ContDynamics.NonlinearSysDT.Operations.IsRegularOn
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MatPow
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NonlinearARX.generalOutputDynExpr`

CORA's `nonlinearARX/computeGO` for a model given as trees, in CORA.cpp's order: along the nominal
run the maps of the window follow the recursion `M ← Ã M`, the columns of the step's inputs and the
selection of its error added. The maps to the output are the last block of the window's.

## Inputs
* `κ` – tuning of the interval functions
* `f` – trees of the next output
* `y₀` – first `p` outputs
* `u` – input signal
* `K` – number of inputs and errors

## Output
* window and maps after every step, if every tree is certified
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The columns of the input `u(t+i)` in the Jacobian by `u(t), …, u(t+p)`, zero for `i > p`. -/
@[step_of NonlinearARX.generalOutputDynExpr]
def NonlinearARX.step_inputBlock (J : Interval (Mat 𝕋 (p * q) ((p + 1) * m))) (t j : ℕ) :
    Interval (Mat 𝕋 (p * q) m) :=
  if h : t ≤ j ∧ j - t < p + 1 then
    ⟨fun s b => J.inf s (finProdFinEquiv (⟨j - t, h.2⟩, b)),
      fun s b => J.sup s (finProdFinEquiv (⟨j - t, h.2⟩, b))⟩
  else Interval.point fun _ _ => zero

/-- The selection of the last output of the window. -/
@[step_of NonlinearARX.generalOutputDynExpr]
def NonlinearARX.step_lastBlock (𝕋 : Type) [FloatOps 𝕋] (q p : ℕ) : Mat 𝕋 (p * q) q :=
  fun s b => if (finProdFinEquiv.symm s).1.val + 1 = p ∧ (finProdFinEquiv.symm s).2 = b then one
    else zero

/-- One step of the maps: the Jacobian times every map, then the columns of the inputs that the
step reads, and the error of the step in the last output. -/
@[step_of NonlinearARX.generalOutputDynExpr]
def NonlinearARX.step_nextWindowMaps [ToRat 𝕋] (κ : ℕ) (f : Fin q → DynExpr 𝕋) (u : ℕ → Vec 𝕋 m)
    (K t : ℕ) (M : NonlinearARX.WindowMaps 𝕋 q m p) : Option (NonlinearARX.WindowMaps 𝕋 q m p) :=
  let g : Fin (p * q) → DynExpr 𝕋 := NonlinearARX.windowTrees f
  let fm : NonlinearSysDT.FloatJacModel 𝕋 (p * q) ((p + 1) * m) (p * q) := .ofDynExpr κ g
  let U := Interval.point (NonlinearARX.feed p u t)
  if NonlinearSysDT.isRegularOn κ g M.W U then
    let At := fm.jacX M.W U
    let J := fm.jacU M.W U
    -- the maps of the `K` inputs and errors, stored
    let B : Vector (Interval (Mat 𝕋 (p * q) m)) K := Vector.ofFn fun j =>
      (Interval.matPlus (Interval.matMul At (M.B j)) (NonlinearARX.step_inputBlock J t j)
        ).materialiseMat
    let F : Vector (Interval (Mat 𝕋 (p * q) q)) K := Vector.ofFn fun j =>
      (Interval.matPlus (Interval.matMul At (M.F j)) (if j.val = t then
        Interval.point (NonlinearARX.step_lastBlock 𝕋 q p) else Interval.point fun _ _ => zero)
        ).materialiseMat
    some
      { W := fm.f M.W U
        A := (Interval.matMul At M.A).materialiseMat
        B := fun j => if h : j < K then B[j] else Interval.point fun _ _ => zero
        F := fun j => if h : j < K then F[j] else Interval.point fun _ _ => zero }
  else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The window and its maps after `t` steps along the nominal run from the window `y₀` under `u`,
for the inputs `u(j)` and the errors with `j < K`; none if a tree is not certified on the run. -/
def NonlinearARX.generalOutputDynExpr [ToRat 𝕋] (κ : ℕ) (f : Fin q → DynExpr 𝕋)
    (y₀ : Vec 𝕋 (p * q)) (u : ℕ → Vec 𝕋 m) (K : ℕ) :
    ℕ → Option (NonlinearARX.WindowMaps 𝕋 q m p)
  | 0 => some
      { W := Interval.point y₀
        A := Interval.point (diagonalBlock fun _ => one)
        B := fun _ => Interval.point fun _ _ => zero
        F := fun _ => Interval.point fun _ _ => zero }
  | t + 1 => (NonlinearARX.generalOutputDynExpr κ f y₀ u K t).bind
      (NonlinearARX.step_nextWindowMaps κ f u K t)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
