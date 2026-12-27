module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.Times
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Interval.cubicBox`

The box of the cubic forms `1/6 Σⱼ zⱼ zᵀ Tᵢⱼ z` over matrices `Tᵢⱼ` in boxes and a `z` in a box: the
remainder of an expansion of order two, CORA's third-order Lagrange remainder. The products are
interval products from the inside out, the row `Tᵢⱼ z` first, each stored once, and the sum is
multiplied by the box of the two roundings of `1/6`.

## Inputs
* `T` – the matrices, one per output and per variable
* `z` – the box of the argument

## Output
* box holding every value of the forms
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {d n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The two roundings of `1/6`, or `[0, 1]` for a scalar that cannot certify `6` to be positive. -/
@[step_of Interval.cubicBox]
def Interval.step_sixth : 𝕋 × 𝕋 :=
  let sD : 𝕋 := addDown (addDown one one) one                       -- 3, down
  let sU : 𝕋 := addUp (addUp one one) one                           -- 3, up
  if ltStrict zero (addDown sD sD) then
    (divDown one (addUp sU sU), divUp one (addDown sD sD))
  else (zero, one)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `1/6 Σⱼ zⱼ zᵀ Tᵢⱼ z` over the boxes. -/
def Interval.cubicBox (T : Fin n → Fin d → Interval (Mat 𝕋 d d)) (z : Interval (Vec 𝕋 d)) :
    Interval (Vec 𝕋 n) :=
  let z := z.materialise
  -- 1. the forms `zᵀ Tᵢⱼ z`, the rows `Tᵢⱼ z` first
  let q : Vector (Interval (Vec 𝕋 d)) n := Vector.ofFn fun i =>
    let N : Vector (Interval (Vec 𝕋 d)) d := Vector.ofFn fun j =>
      (Interval.mtimesIntervalMat (T i j) z).materialise
    (Interval.mtimesIntervalMat
      ⟨fun j l => (N.get j).inf l, fun j l => (N.get j).sup l⟩ z).materialise
  -- 2. the sum over the variables
  let s := (Interval.mtimesIntervalMat
    ⟨fun i j => (q.get i).inf j, fun i j => (q.get i).sup j⟩ z).materialise
  -- 3. a sixth of it
  let c : 𝕋 × 𝕋 := Interval.step_sixth
  s.times ⟨fun _ => c.1, fun _ => c.2⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
