module

public import CORALean.ContSet.Interval.Float.Operations.MulHi
public import CORALean.ContSet.Interval.Float.Operations.MulLo
public import CORALean.Global.Float.Hyperbolic
public import CORALean.Global.Float.TrigRange
public import CORALean.Global.StepOf
public import CORALean.NN.Layers.Definitions.ActivationName
public import CORALean.NN.Layers.Operations.FloorEnclosure
public import CORALean.NN.Layers.Operations.OnePlusExpDown
public import CORALean.NN.Layers.Operations.SignEnclosure

@[expose] public section

/-!
# The range of an activation

An interval that holds the function of the name over `[l, u]`, each end from the end of the
argument that decides it: the logistic function as `1 / (1 + exp (-t))`, the reciprocal as `1 /
max(t, 1)`. At round to nearest a point `l = u` gives the machine's value at both ends. `expUp k`
bounds the exponential for arguments up to `2 ^ k / 2`; above, the logistic function takes `0`
below, the hyperbolic tangent `1` above, and the exponential has no range.

## Inputs
* `k` – reduction depth of the elementary functions
* `f` – name of the activation
* `l` – lower end
* `u` – upper end

## Output
* the range, `none` for an exponential above its bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- At most `2 ^ k / 2`, the bound that `expUp k` asks of its argument. -/
@[step_of ActivationName.range]
def ActivationName.step_expCap (k : ℕ) : 𝕋 := (fun a => addDown a a)^[k] (half one)

/-- The range of `t * t`: zero below where the ends have no certified sign. -/
@[step_of ActivationName.range]
def ActivationName.step_square (l u : 𝕋) : Interval 𝕋 :=
  ⟨if le zero l then mulDown l l else if le u zero then mulDown u u else zero,
   maximum (mulUp l l) (mulUp u u)⟩

/-- The range of the logistic function `1 / (1 + exp (-t))`: `0` below where `exp` has no bound. -/
@[step_of ActivationName.range]
def ActivationName.step_sigmoid (k : ℕ) (l u : 𝕋) : Interval 𝕋 :=
  ⟨if le (neg l) (step_expCap k) then
      divDown one (maximum one (addUp one (expUp k (neg l)))) else zero,
   divUp one (onePlusExpDown k (neg u))⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The range of the function on `[l, u]`. -/
def ActivationName.range (k : ℕ) (f : ActivationName) (l u : 𝕋) : Option (Interval 𝕋) :=
  match f with
  | .identity => some ⟨l, u⟩
  | .relu => some ⟨maximum l zero, maximum u zero⟩
  | .sigmoid => some (step_sigmoid k l u)
  | .tanh => some ⟨tanhDown k l, if le u (step_expCap k) then tanhUp k u else one⟩
  | .exp => if le u (step_expCap k) then some ⟨expDown k l, expUp k u⟩ else none
  | .sin => some (sinRange k l u)
  | .cos => some (cosRange k l u)
  | .reciprocal => some ⟨divDown one (maximum u one), divUp one (maximum l one)⟩
  | .square => some (step_square l u)
  | .cube =>
    let s := step_square l u
    some ⟨Interval.mulLo s.inf s.sup l u, Interval.mulHi s.inf s.sup l u⟩
  | .sign => some ⟨(signEnclosure.enclose l).inf, (signEnclosure.enclose u).sup⟩
  | .floor => some ⟨(floorEnclosure.enclose l).inf, (floorEnclosure.enclose u).sup⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
