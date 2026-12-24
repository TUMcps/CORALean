module

public import CORALean.ContDynamics.LinearARX.Definitions.Basic
public import CORALean.ContDynamics.LinearARX.LinearARX
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MatPow
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearARX.generalOutputFloat`

CORA's `linearARX/computeGO` in directed rounding, in CORA.cpp's order: the recursion of the model
runs on the coefficients, `C_k = Σ_i A_i C_(k-i)` and `D_kj = B_(k-j) + Σ_i A_i D_(k-i,j)`, the
first lag first. `computeGOFloat` goes through powers of the converted system.

## Inputs
* `sys` – ARX system
* `K` – number of time points

## Output
* maps of the outputs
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

/-- The zero matrix as an interval. -/
@[step_of LinearARX.generalOutputFloat]
def LinearARX.step_zeroMat (r c : ℕ) : Interval (Mat 𝕋 r c) := Interval.point fun _ _ => zero

/-- The first `p` outputs are given: the selection of `y(k)`, and no input. -/
@[step_of LinearARX.generalOutputFloat]
def LinearARX.step_givenMaps (k : ℕ) : LinearARX.OutputMaps 𝕋 q m p :=
  ⟨Interval.point fun i s =>
      if (finProdFinEquiv.symm s).1.val = k ∧ (finProdFinEquiv.symm s).2 = i then one else zero,
    fun _ => LinearARX.step_zeroMat q m⟩

/-- The recursion of the model on the maps: `C_k = Σ_i A_i C_{k-i}` and
`D_kj = B_{k-j} + Σ_i A_i D_{k-i,j}`, from the first lag on. `prev i` holds the maps of `k-1-i`. -/
@[step_of LinearARX.generalOutputFloat]
def LinearARX.step_nextMaps (sys : LinearARX 𝕋 q m p) (K k : ℕ)
    (prev : Fin p → LinearARX.OutputMaps 𝕋 q m p) : LinearARX.OutputMaps 𝕋 q m p :=
  let C := (List.finRange p).foldl (fun acc i =>
    (Interval.matPlus acc
      (Interval.matMul (Interval.point (sys.Abar i)) (prev i).C)).materialiseMat)
    (LinearARX.step_zeroMat q (p * q))
  -- the inputs before `K`, stored
  let D : Vector (Interval (Mat 𝕋 q m)) K := Vector.ofFn fun j => (List.finRange p).foldl
    (fun acc i => (Interval.matPlus acc
      (Interval.matMul (Interval.point (sys.Abar i)) ((prev i).D j))).materialiseMat)
    (if h : j ≤ k ∧ k - j < p + 1 then Interval.point (sys.Bbar ⟨k - j, h.2⟩)
      else LinearARX.step_zeroMat q m)
  ⟨C, fun j => if h : j < K then D[j] else LinearARX.step_zeroMat q m⟩

/-- The maps of the time points before `k`, the latest first. -/
@[step_of LinearARX.generalOutputFloat]
def LinearARX.step_mapsBefore (sys : LinearARX 𝕋 q m p) (K : ℕ) :
    ℕ → List (LinearARX.OutputMaps 𝕋 q m p)
  | 0 => []
  | k + 1 =>
    let before := sys.step_mapsBefore K k
    (if k < p then LinearARX.step_givenMaps k
      else sys.step_nextMaps K k fun i => before.getD i (LinearARX.step_givenMaps 0)) :: before


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The maps of the outputs of the time points `0, …, K - 1`. -/
def LinearARX.generalOutputFloat (sys : LinearARX 𝕋 q m p) (K : ℕ) :
    List (LinearARX.OutputMaps 𝕋 q m p) := (sys.step_mapsBefore K K).reverse

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
