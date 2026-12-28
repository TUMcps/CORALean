module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The cosine of a box from the extremes of the cosine, as CORA.cpp computes it

`cos.cpp`: the maximum of the cosine on `[lb, ub]`, after a shift by whole periods, is `1` if the
upper end is positive and else the larger of the two end values; the minimum is the negated
maximum of the cosine shifted by `π`. The cosine, the ceiling and `π` are arguments: CORA.cpp
takes the machine's at round-to-nearest, without any guarantee on the rounding
(`Interval.cos` is the guaranteed enclosure), and `Interval.mem_cosExtrema` is the statement at the
reals.

## Inputs
* `cos` – cosine
* `ceil` – least integer above
* `pi` – π
* `I` – box

## Output
* box of the cosines of the points of `I`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The maximum of the cosine on `[lb, ub]`: the ends are shifted down by the periods that bring
`lb` to `(-2π, 0]`, then `sign(ub)` covers a period's start inside. -/
@[step_of Interval.cosExtrema]
def Interval.step_cosMax (cos ceil : 𝕋 → 𝕋) (pi lb ub : 𝕋) : 𝕋 :=
  let twoPi := mulUp (addUp one one) pi
  let k := ceil (divUp lb twoPi)
  let a := addUp lb (neg (mulUp k twoPi))
  let b := addUp ub (neg (mulUp k twoPi))
  let sign := if !le b zero then one else if !le zero b then neg one else zero
  maximum sign (maximum (cos a) (cos b))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of the cosines of a box. -/
def Interval.cosExtrema (cos ceil : 𝕋 → 𝕋) (pi : 𝕋) (I : Interval (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  ⟨fun i => neg (Interval.step_cosMax cos ceil pi (addUp (I.inf i) (neg pi))
      (addUp (I.sup i) (neg pi))),
    fun i => Interval.step_cosMax cos ceil pi (I.inf i) (I.sup i)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
