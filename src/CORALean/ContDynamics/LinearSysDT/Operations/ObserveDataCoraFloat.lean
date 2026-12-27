module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's data of the set-based observers, in floats

What every observer of CORA.cpp's `LinearSysDT::observe` reads from the system and the problem
(`priv_observe_data`), in its order, so that a run at the round-to-nearest scalar is CORA.cpp's bit
for bit. In directed rounding each vector is a box that holds the exact one
(`observeDataCoraFloat_mem`), a point at round-to-nearest: the measurement `y(k)` without the known
part of the output, `(y(k) - D u(k)) - k`, and the known part of each step, `(0 + B u(k)) + c`. A
term whose matrix or input is absent is left out, as CORA.cpp leaves it out, rather than added as
zero. The disturbance and the noise sets are mapped by `E` and `F` with `Zonotope.mtimes`; the
observers of [1] read the sets as they come out of this.

## Inputs
* `B` – the input matrix, if any
* `c` – the state offset, if any
* `D` – the feedthrough matrix, if any
* `k` – the output offset, if any
* `u` – the inputs, one per step (the last measurement may have none)
* `y` – the measurements, one per step

## Output
* boxes of the measurements without the known part of the output, and of the known parts of the
  steps

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The measurement `y` without `D u` (when there is an input and `D`) and then without `k`. -/
@[step_of LinearSysDT.observeDataCoraFloat]
def step_measurementCoraFloat (D : Option (Mat 𝕋 p m)) (k : Option (Vec 𝕋 p))
    (u : Option (Vec 𝕋 m)) (y : Vec 𝕋 p) : Interval (Vec 𝕋 p) :=
  let y₁ : Interval (Vec 𝕋 p) := match u, D with
    | some u, some D =>
      (Interval.point y).minus (Interval.mtimesIntervalMat (Interval.point D) (Interval.point u))
    | _, _ => Interval.point y
  match k with
  | some k => y₁.minus (Interval.point k)
  | none => y₁

/-- The known part of a step: the zero vector plus `B u` (when there is an input and `B`), then
plus `c`. -/
@[step_of LinearSysDT.observeDataCoraFloat]
def step_driftCoraFloat (B : Option (Mat 𝕋 n m)) (c : Option (Vec 𝕋 n))
    (u : Option (Vec 𝕋 m)) : Interval (Vec 𝕋 n) :=
  let d₁ : Interval (Vec 𝕋 n) := match u, B with
    | some u, some B =>
      (Interval.origin n).plus (Interval.mtimesIntervalMat (Interval.point B) (Interval.point u))
    | _, _ => Interval.origin n
  match c with
  | some c => d₁.plus (Interval.point c)
  | none => d₁

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The measurements without the known part of the output, one box per measurement, and the known
parts of the steps, one box fewer. -/
def LinearSysDT.observeDataCoraFloat (B : Option (Mat 𝕋 n m)) (c : Option (Vec 𝕋 n))
    (D : Option (Mat 𝕋 p m)) (k : Option (Vec 𝕋 p)) (u : List (Vec 𝕋 m)) (y : List (Vec 𝕋 p)) :
    List (Interval (Vec 𝕋 p)) × List (Interval (Vec 𝕋 n)) :=
  (y.mapIdx fun i yi => (LinearSysDT.step_measurementCoraFloat D k u[i]? yi).materialise,
    (List.range (y.length - 1)).map fun i =>
      (LinearSysDT.step_driftCoraFloat B c u[i]?).materialise)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
