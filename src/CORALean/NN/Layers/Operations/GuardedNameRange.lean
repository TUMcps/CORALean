module

public import CORALean.NN.Layers.Definitions.GuardedName
public import CORALean.Global.Float.Exp
public import CORALean.Global.Float.Log
public import CORALean.Global.Float.Sqrt
public import CORALean.NN.Layers.Operations.OnePlusExpDown
public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `GuardedName.range`, the range of a guarded activation on a box

The ends of the range, rounded outward, or none where the guard fails: the inverse and the inverse
square root need a positive lower end and the root a nonnegative one. Softplus has no guard: its
logarithm is taken of a number in `[1, 2]`.

## Inputs
* `k` – reduction depth of the exponential and of the logarithm
* `p` – steps of the square root and of the logarithm's bisection
* `f` – name of the activation
* `l` – lower end of the box
* `u` – upper end of the box

## Output
* the range, or none
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `log(1 + e^x)` from below: for `x ≥ 0` as `x + log(1 + e^(-x))`, so that the logarithm's
argument is at most `2`. -/
@[step_of GuardedName.range]
def GuardedName.step_softplusLo (k p : ℕ) (x : 𝕋) : 𝕋 :=
  if le zero x then addDown x (logDown 24 p (onePlusExpDown k (neg x)))
  else if le x zero then logDown 24 p (onePlusExpDown k x)
  else zero

/-- `log(1 + e^x)` from above, split the same way; none where the sign of `x` is not decided. -/
@[step_of GuardedName.range]
def GuardedName.step_softplusHi (k p : ℕ) (x : 𝕋) : Option 𝕋 :=
  if le zero x then some (addUp x (logUp 24 p (addUp one (expUp k (neg x)))))
  else if le x zero then some (logUp 24 p (addUp one (expUp k x)))
  else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The range of the function on `[l, u]`, or none where the box fails the guard. -/
def GuardedName.range (k p : ℕ) (f : GuardedName) (l u : 𝕋) : Option (Interval 𝕋) :=
  match f with
  | .inverse =>
    if ltStrict zero l && ltStrict zero u then some ⟨divDown one u, divUp one l⟩ else none
  | .softplus =>
    (GuardedName.step_softplusHi k p u).map fun hi => ⟨GuardedName.step_softplusLo k p l, hi⟩
  | .root => if le zero l then some ⟨sqrtDown p l, sqrtUp p u⟩ else none
  | .invSqrtRoot =>
    if ltStrict zero l && ltStrict zero (sqrtDown p l) then
      some ⟨divDown one (sqrtUp p u), divUp one (sqrtDown p l)⟩
    else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
