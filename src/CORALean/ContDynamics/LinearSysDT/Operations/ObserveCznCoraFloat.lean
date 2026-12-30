module

public import CORALean.ContSet.ConZonotope.Float.Operations.ConIntersect
public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectStrip
public import CORALean.ContSet.ConZonotope.Float.Operations.Materialise
public import CORALean.ContSet.ConZonotope.Float.Operations.Mtimes
public import CORALean.ContSet.ConZonotope.Float.Operations.Plus
public import CORALean.ContSet.ConZonotope.Float.Operations.Reduce
public import CORALean.ContSet.Conversion.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContDynamics.LinearSysDT.Operations.StripWidthsCoraFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's observers in constrained zonotopes, in floats

CORA.cpp's `priv_observe_czn` (CZN-A and CZN-B of [1]): the estimate is a constrained zonotope,
`X₀` cut by `y(0)`, then the prediction `A R + d(k) + W` cut by `y(k+1)` and reduced to the order
`ρ`. Without a gain (CZN-A) the cut keeps the states whose output `C x` lies in `y - V`; with the
gains `L k` (CZN-B) it is the strips `|C x - (y - c_V)| ≤ σ`, `σ` the radius of the box of `V`, at
the gain of the step. A gain is an input: any gain gives an enclosure. A measurement known to within
a box `[y̲, ȳ]` is cut at `ȳ`, the strips widened by `ȳ - y̲`. Bit for bit at nearest, where the
boxes are points; `observeCznCoraFloat_outer` holds in directed rounding.

## Inputs
* `A` – state matrix
* `C` – output matrix
* `gain` – none for CZN-A, the gain of every step for CZN-B
* `X₀` – initial set
* `W` – disturbance zonotope
* `V` – noise zonotope
* `ρ` – order of the estimates
* `y` – boxes of the measurements
* `d` – boxes of the known parts of the steps

## Output
* one estimate per measurement

## References

* [1] [J. K. Scott, D. M. Raimondo, G. R. Marseglia and R. D. Braatz. "Constrained zonotopes: A new
      tool for set-based estimation and fault detection". Automatica,
      2016.](../../../../../references/2016/scott-automatica-constrained-zonotopes.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- The measurements that the noise allows about `y`: the box of `y` plus `-V`, `-V` the matrix
`-I` times `V`. -/
@[step_of LinearSysDT.observeCznCoraFloat]
def step_cznOutputsFloat (V : Zonotope (Vec 𝕋 p)) (y : Interval (Vec 𝕋 p)) :
    Zonotope (Vec 𝕋 p) :=
  Zonotope.plus (Zonotope.pointIn y)
    (Zonotope.mtimes (fun i j => if i = j then neg one else zero) V)

/-- The cut of step `k` of `R` by the measurement `y`. -/
@[step_of LinearSysDT.observeCznCoraFloat]
def step_cznCutFloat (C : Mat 𝕋 p n) (V : Zonotope (Vec 𝕋 p)) (gain : Option (ℕ → Mat 𝕋 n p))
    (k : ℕ) (R : ConZonotope 𝕋 (Vec 𝕋 n)) (y : Interval (Vec 𝕋 p)) :
    ConZonotope 𝕋 (Vec 𝕋 n) :=
  match gain with
  | none => R.conIntersect (step_cznOutputsFloat V y).conZonotope C
  | some L =>
    let m := y.minus (Interval.point V.c)
    let σ := LinearSysDT.stripWidthsCoraFloat V
    R.intersectStrip C (fun i => addUp (σ i) (subUp (m.sup i) (m.inf i))) m.sup (L k)

/-- The estimates after the first. -/
@[step_of LinearSysDT.observeCznCoraFloat]
def step_cznRunFloat (A : Mat 𝕋 n n)
    (cut : ℕ → ConZonotope 𝕋 (Vec 𝕋 n) → Interval (Vec 𝕋 p) → ConZonotope 𝕋 (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (ρ : ℕ) :
    ℕ → ConZonotope 𝕋 (Vec 𝕋 n) → List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n)) →
      List (ConZonotope 𝕋 (Vec 𝕋 n))
  | _, _, [] => []
  | k, R, (y, d) :: rest =>
    let predicted := ConZonotope.materialise
      (((ConZonotope.mtimes A R).plus (Zonotope.pointIn d).conZonotope).plus W.conZonotope)
    let R' := ConZonotope.materialise
      ((ConZonotope.materialise (cut k predicted y)).reduce ρ)
    R' :: step_cznRunFloat A cut W ρ (k + 1) R' rest

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one per measurement: `X₀` cut by the first, then the cut predictions. -/
def LinearSysDT.observeCznCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n)
    (gain : Option (ℕ → Mat 𝕋 n p)) (X₀ : ConZonotope 𝕋 (Vec 𝕋 n)) (W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) (y : List (Interval (Vec 𝕋 p)))
    (d : List (Interval (Vec 𝕋 n))) : List (ConZonotope 𝕋 (Vec 𝕋 n)) :=
  let cutAt := LinearSysDT.step_cznCutFloat C V gain
  match y with
  | [] => []
  | y₀ :: ys =>
    let R₀ := ConZonotope.materialise (cutAt 0 X₀ y₀)
    R₀ :: LinearSysDT.step_cznRunFloat A cutAt W ρ 1 R₀ (ys.zip d)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
