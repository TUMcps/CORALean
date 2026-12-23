module

public import CORALean.Global.LinProg.Certify.Operations.InHullCertified

@[expose] public section

/-!
# The extreme points of a cloud, each drop proved

CORA.cpp's `priv_extreme_points` while its programs are checked: from the last point to the first,
a point proved in the hull of the others that are still kept is dropped, so that of equal points the
first stays. A point whose membership is not proved is kept: the hull never shrinks.

## Inputs
* `points` – the points, one row of equal length each

## Output
* the positions of the points that are kept, in order, or the error: rows of different lengths, or
  what the solver raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The points kept after the point `i` is tested. -/
@[step_of extremePointsCertified]
def step_testPoint (points : Array (Array 𝕋)) (keep : Array Bool) (i : ℕ) :
    Except String (Array Bool) := do
  let others := othersFloat points keep i
  if ← inHullCertified others (points.getD i #[]) then pure (keep.set! i false) else pure keep


-- =====================================  MAIN DEFINITION  ====================================== --

def extremePointsCertified (points : Array (Array 𝕋)) : Except String (Array ℕ) := do
  -- 1. rows of one length
  if !(points.all fun v => v.size == (points.getD 0 #[]).size) then
    throw "extremePoints: the points differ in length"
  -- 2. from the back, a point proved in the hull of the others goes
  let keep ← ((List.range points.size).reverse).foldlM (step_testPoint points)
    (Array.replicate points.size true)
  -- 3. the positions of the points that are kept
  pure ((List.range points.size).filter fun i => keep.getD i false).toArray

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
