module

public import CORALean.ContDynamics.LinearSysDT.Definitions.ObserveIntervalStateCora
public import CORALean.ContDynamics.LinearSysDT.Operations.ErrMatFloat
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesIntervalMatStored
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's interval observer, in floats

CORA.cpp's interval observer (`priv_observe_interval`, Hinf-G with its gain `L`) in its order: at
round-to-nearest it is CORA.cpp's bit for bit, and in directed rounding the errors go into the error
boxes (`observeIntervalCoraFloat_outer`). The Luenberger observer `x̂(k+1) = (A x̂(k) + d(k)) + L
(y(k) - C x̂(k))` runs from the center of `X₀`; its error is, with `M = A - L C`, `M^k (X₀ - x̂(0))`
plus the sum of `M^j (E W - L V)`, and the estimate is `x̂(k)` plus the box of each part
[1, Alg. 1]. The first estimate is the box of `X₀`; CORA's moves it by its own center
(`observeInterval_cora_counterexample`). `d` and `y` are those of `observeDataCoraFloat`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `L` – the gain
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope, mapped by `E`
* `V` – the noise zonotope, mapped by `F`
* `y` – boxes of the measurements without the known part of the output
* `d` – boxes of the known parts of the steps

## Output
* the estimates, one box per measurement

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

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The vector with its entries stored, so that a later step does not recompute its history. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_storeCoraFloat (v : Vec 𝕋 n) : Vec 𝕋 n :=
  let a : Vector 𝕋 n := Vector.ofFn v
  fun i => a[i.val]'i.isLt

/-- The radius of the box of a zonotope about its center: each generator's absolute value summed
from the last, then the error box. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_boxRadiusCoraFloat (Z : Zonotope (Vec 𝕋 n)) : Vec 𝕋 n :=
  fun i => addUp (sumUp fun j => absolute (Z.G j i)) (Z.I_error.normMag i)

/-- The first state: `x̂` the center of `X₀`, `D = W - L V`. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_startCoraFloat (L : Mat 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) :
    ObserveIntervalStateCora 𝕋 n where
  x := X₀.c
  E₀ := { X₀ with c := fun _ => zero }
  D := Zonotope.plus W (Zonotope.mtimes (-L) V)
  c := Interval.origin n
  r := fun _ => zero

/-- One step: the observer with the measurement `y` and the known part `d`, its rounding error in
the error box of `E₀`; the errors through `M`, the box of `D` added to the sums before `D` is
mapped. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_advanceCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (M : Interval (Mat 𝕋 n n))
    (L : Mat 𝕋 n p) (y : Interval (Vec 𝕋 p)) (d : Interval (Vec 𝕋 n))
    (s : ObserveIntervalStateCora 𝕋 n) : ObserveIntervalStateCora 𝕋 n :=
  let innovation := (y.minus
    (Interval.mtimesIntervalMat (Interval.point C) (Interval.point s.x))).materialise
  let next := (((Interval.mtimesIntervalMat (Interval.point A) (Interval.point s.x)).plus d).plus
    (Interval.mtimesIntervalMat (Interval.point L) innovation)).materialise
  let ME₀ := Zonotope.mtimesIntervalMatStored M s.E₀
  let rD := step_boxRadiusCoraFloat s.D
  { x := next.inf
    E₀ := Zonotope.materialise
      { ME₀ with I_error := ME₀.I_error.plus (Interval.residual next.inf next.sup next.inf) }
    D := Zonotope.materialise (Zonotope.mtimesIntervalMatStored M s.D)
    c := (s.c.plus (Interval.point s.D.c)).materialise
    r := step_storeCoraFloat fun a => addUp (s.r a) (rD a) }

/-- The estimate: `x̂ + c ∓ (r + radius of E₀)`; the center of `E₀` is `0` unless it was rounded. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_estimateCoraFloat (s : ObserveIntervalStateCora 𝕋 n) : Interval (Vec 𝕋 n) :=
  let rE := step_boxRadiusCoraFloat s.E₀
  let w : Vec 𝕋 n := fun a => addUp (addUp (s.r a) (rE a)) (absolute (s.E₀.c a))
  let xc := (Interval.point s.x).plus s.c
  ⟨fun a => subDown (xc.inf a) (w a), fun a => addUp (xc.sup a) (w a)⟩

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one box per measurement: the box of `X₀`, then one per step. -/
def LinearSysDT.observeIntervalCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p))
    (y : List (Interval (Vec 𝕋 p))) (d : List (Interval (Vec 𝕋 n))) : List (Interval (Vec 𝕋 n)) :=
  let M := (LinearSysDT.errMatFloat A L C).materialiseMat
  let states := (y.zip d).scanl (fun s yd =>
    LinearSysDT.step_advanceCoraFloat A C M L yd.1 yd.2 s)
    (LinearSysDT.step_startCoraFloat L X₀ W V)
  states.map LinearSysDT.step_estimateCoraFloat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
