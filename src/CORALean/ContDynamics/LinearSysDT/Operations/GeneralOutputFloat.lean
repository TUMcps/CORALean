module

public import CORALean.ContDynamics.LinearSysDT.Definitions.GeneralOutput
public import CORALean.ContDynamics.LinearSysDT.LinearSysDT
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MatPow
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point

@[expose] public section

/-!
# `LinearSysDT.generalOutputFloat`

CORA's `linearSysDT/computeGO` in directed rounding, in CORA.cpp's order: the powers `A^i = A
A^(i-1)` once, then `A^i B` and `C (A^i B)`. The outputs of a run are linear in its initial state
and its inputs with the matrices `C` and `D`.

## Inputs
* `sys` – system

## Output
* interval matrices of every time point
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The general output model of the stored system, its products in the order `C (A^i B)`. -/
def LinearSysDT.generalOutputFloat (sys : LinearSysDT 𝕋 n) :
    LinearSysDT.GeneralOutput 𝕋 n sys.m sys.q :=
  -- the powers `A^i = A A^(i-1)`, and the blocks `A^i B`
  let power := (Interval.point sys.A).matPow
  let AB := fun i => (Interval.matMul (power i) (Interval.point sys.B)).materialiseMat
  { A := fun k => power (k + 1)
    B := fun k j => if j ≤ k then AB (k - j) else Interval.point fun _ _ => zero
    C := fun k => Interval.matMul (Interval.point sys.C) (power k)
    D := fun k j =>
      if j = k then Interval.point sys.D
      else if j < k then Interval.matMul (Interval.point sys.C) (AB (k - 1 - j))
      else Interval.point fun _ _ => zero }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
