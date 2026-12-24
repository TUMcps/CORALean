module

public import CORALean.NN.Layers.Operations.ActivationNameRange

@[expose] public section

/-!
# The range of the derivative of an activation

Per name in CORA.cpp's order, from the function's own range where it takes the value: `v (1 - v)`
of the logistic function, `1 - v v` of the hyperbolic tangent, `-v v` of the reciprocal. At round
to nearest a point `l = u` gives the machine's value at both ends.

## Inputs
* `k` – reduction depth of the elementary functions
* `f` – name of the activation
* `l` – lower end
* `u` – upper end

## Output
* the range, `none` where the function has none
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

/-- The product of two boxes. -/
@[step_of ActivationName.derivRange]
def ActivationName.step_mul (I J : Interval 𝕋) : Interval 𝕋 :=
  ⟨Interval.mulLo I.inf I.sup J.inf J.sup, Interval.mulHi I.inf I.sup J.inf J.sup⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def ActivationName.derivRange (k : ℕ) (f : ActivationName) (l u : 𝕋) :
    Option (Interval 𝕋) :=
  match f with
  | .identity => some ⟨one, one⟩
  | .relu => some ⟨if ltStrict zero l then one else zero, if le u zero then zero else one⟩
  | .sigmoid => (ActivationName.sigmoid.range k l u).map fun V =>
    step_mul V ⟨subDown one V.sup, subUp one V.inf⟩
  | .tanh => do
    let V ← ActivationName.tanh.range k l u
    let s ← ActivationName.square.range k V.inf V.sup
    pure ⟨subDown one s.sup, subUp one s.inf⟩
  | .exp => ActivationName.exp.range k l u
  | .sin => ActivationName.cos.range k l u
  | .cos => (ActivationName.sin.range k l u).map fun V => ⟨neg V.sup, neg V.inf⟩
  -- zero up to 1, else less the square of the function's value
  | .reciprocal => do
    let V ← ActivationName.reciprocal.range k l u
    let s ← ActivationName.square.range k V.inf V.sup
    pure ⟨if le u one then zero else neg s.sup, if ltStrict one l then neg s.inf else zero⟩
  | .square => some ⟨addDown l l, addUp u u⟩
  | .cube => (ActivationName.square.range k l u).map fun s =>
    step_mul s ⟨addDown one (addDown one one), addUp one (addUp one one)⟩
  | .sign => some ⟨zero, zero⟩
  | .floor => some ⟨zero, zero⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
