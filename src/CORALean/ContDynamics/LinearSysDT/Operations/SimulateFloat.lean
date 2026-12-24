module

public import CORALean.ContDynamics.LinearSysDT.LinearSysDT
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSysDT.simulateFloat`

CORA's `linearSysDT/simulate` of the whole equation in directed rounding, in CORA.cpp's order:
`x(k+1) = ((A x + B u) + c) + E w` and `y(k) = ((C x + D u) + k) + F v`. At a rounding that is the
same both ways the ends are the numbers of a plain run. `simulateBox` is the canonical form with
the input in state coordinates.

## Inputs
* `sys` – system
* `x₀` – initial state
* `u` – input signal
* `w` – disturbance signal
* `v` – noise signal
* `k` – step

## Output
* boxes of the state and the output
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The step `((A X + B u) + c) + E w` in directed rounding, in this order. -/
@[step_of LinearSysDT.simulateFloat]
def LinearSysDT.step_nextFloat (sys : LinearSysDT 𝕋 n) (X : Interval (Vec 𝕋 n))
    (u : Vec 𝕋 sys.m) (w : Vec 𝕋 sys.r) : Interval (Vec 𝕋 n) :=
  ((((Interval.mtimes sys.A X).plus (Interval.mtimes sys.B (Interval.point u))).plus
    (Interval.point sys.c)).plus (Interval.mtimes sys.E (Interval.point w))).materialise

/-- The output `((C X + D u) + k) + F v` in directed rounding, in this order. -/
@[step_of LinearSysDT.simulateFloat]
def LinearSysDT.step_outputFloat (sys : LinearSysDT 𝕋 n) (X : Interval (Vec 𝕋 n))
    (u : Vec 𝕋 sys.m) (v : Vec 𝕋 sys.s) : Interval (Vec 𝕋 sys.q) :=
  ((((Interval.mtimes sys.C X).plus (Interval.mtimes sys.D (Interval.point u))).plus
    (Interval.point sys.k)).plus (Interval.mtimes sys.F (Interval.point v))).materialise

/-- The boxes of the state after every number of steps. -/
@[step_of LinearSysDT.simulateFloat]
def LinearSysDT.step_statesFloat (sys : LinearSysDT 𝕋 n) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m)
    (w : ℕ → Vec 𝕋 sys.r) : ℕ → Interval (Vec 𝕋 n)
  | 0 => Interval.point x₀
  | k + 1 => sys.step_nextFloat (sys.step_statesFloat x₀ u w k) (u k) (w k)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes of the state and of the output at step `k`. -/
def LinearSysDT.simulateFloat (sys : LinearSysDT 𝕋 n) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m)
    (w : ℕ → Vec 𝕋 sys.r) (v : ℕ → Vec 𝕋 sys.s) (k : ℕ) :
    Interval (Vec 𝕋 n) × Interval (Vec 𝕋 sys.q) :=
  let X := sys.step_statesFloat x₀ u w k
  (X, sys.step_outputFloat X (u k) (v k))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
