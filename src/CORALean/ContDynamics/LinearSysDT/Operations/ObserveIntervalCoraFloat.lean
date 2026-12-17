module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's interval observer, in floats

CORA.cpp's interval observer (`priv_observe_interval`, Hinf-G with its gain `L`), every operation in
its order, so that a run at the round-to-nearest scalar is CORA.cpp's bit for bit. The Luenberger
observer `x̂(k+1) = (A x̂(k) + d(k)) + L (y(k) - C x̂(k))` runs from the center of `X₀`; its error
is, with `M` the matrix `A - L C`, `M^k (X₀ - x̂(0))` plus the sum over the steps of `M^j (E W - L
V)`, and the estimate is `x̂(k)` plus the box of each part [1, Alg. 1]. The first estimate is the
box of `X₀` (CORA's `observe_interval` moves it by its own center, the counterexample
`observeInterval_cora_counterexample`; `LinearSysDT.observeIntervalFloat` is CORA's form in directed
rounding). `d(k)` and `y(k)` are those of `LinearSysDT.observeDataCoraFloat`.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `L` – the gain
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope, mapped by `E`
* `V` – the noise zonotope, mapped by `F`
* `y` – the measurements without the known part of the output
* `d` – the known parts of the steps

## Output
* the estimates, one box per measurement

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- `M = A - L C`, the product summed from the last term. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_errorMatrixIntervalCoraFloat (A : Mat 𝕋 n n) (L : Mat 𝕋 n p) (C : Mat 𝕋 p n) :
    Mat 𝕋 n n :=
  fun a b => subDown (A a b) (sumDown fun i => mulDown (L a i) (C i b))

/-- The vector with its entries stored, so that a later step does not recompute its history. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_storeCoraFloat (v : Vec 𝕋 n) : Vec 𝕋 n :=
  let a : Vector 𝕋 n := Vector.ofFn v
  fun i => a[i.val]'i.isLt

/-- The radius of the box of a zonotope: each generator's absolute value summed from the last. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_boxRadiusCoraFloat (Z : Zonotope (Vec 𝕋 n)) : Vec 𝕋 n :=
  fun i => sumUp fun j => absolute (Z.G j i)

/-- The observer `x̂`, the error `E₀` of `X₀` through `M^k`, the error `D` of the next step and the
sums of the centers and of the radii of the errors of the steps so far. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_startCoraFloat (L : Mat 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) :
    Vec 𝕋 n × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Vec 𝕋 n :=
  (X₀.c, { X₀ with c := fun _ => zero },
    Zonotope.plus W (Zonotope.mtimes (-L) V), fun _ => zero, fun _ => zero)

/-- One step: the observer with the measurement `y` and the known part `d`, the errors through `M`,
the box of `D` added to the sums before `D` is mapped. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_advanceCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (M : Mat 𝕋 n n) (L : Mat 𝕋 n p)
    (y : Vec 𝕋 p) (d : Vec 𝕋 n)
    (s : Vec 𝕋 n × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Vec 𝕋 n) :
    Vec 𝕋 n × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Vec 𝕋 n :=
  let (x, E₀, D, c, r) := s
  let innovation : Vec 𝕋 p := fun i => subDown (y i) (mulVecDown C x i)
  let x' : Vec 𝕋 n := fun a =>
    addDown (addDown (mulVecDown A x a) (d a)) (mulVecDown L innovation a)
  let rD := step_boxRadiusCoraFloat D
  (step_storeCoraFloat x', Zonotope.materialise (Zonotope.mtimes M E₀),
    Zonotope.materialise (Zonotope.mtimes M D), step_storeCoraFloat fun a => addDown (c a) (D.c a),
    step_storeCoraFloat fun a => addDown (r a) (rD a))

/-- The estimate: `x̂ + c ∓ (r + radius of E₀)`. -/
@[step_of LinearSysDT.observeIntervalCoraFloat]
def step_estimateCoraFloat
    (s : Vec 𝕋 n × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Vec 𝕋 n) :
    Interval (Vec 𝕋 n) :=
  let (x, E₀, _, c, r) := s
  let rE := step_boxRadiusCoraFloat E₀
  let w : Vec 𝕋 n := fun a => addDown (r a) (rE a)
  ⟨fun a => subDown (addDown (x a) (c a)) (w a), fun a => addDown (addDown (x a) (c a)) (w a)⟩

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one box per measurement: the box of `X₀`, then one per step. -/
def LinearSysDT.observeIntervalCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (y : List (Vec 𝕋 p))
    (d : List (Vec 𝕋 n)) : List (Interval (Vec 𝕋 n)) :=
  let M := LinearSysDT.step_errorMatrixIntervalCoraFloat A L C
  let states := (y.zip d).scanl (fun s yd =>
    LinearSysDT.step_advanceCoraFloat A C M L yd.1 yd.2 s)
    (LinearSysDT.step_startCoraFloat L X₀ W V)
  states.map LinearSysDT.step_estimateCoraFloat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
