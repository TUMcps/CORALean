module

public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.OfError
public import CORALean.ContSet.Zonotope.Float.Operations.Plus

@[expose] public section

/-!
# The image under a matrix known up to an interval

CORA.cpp maps by a stored matrix `M`, its exponential or its Taylor term, which only approximates
the exact matrix. The image keeps the center and the generators `M c`, `M G`, and the box `(IM - M)
Z` of what every matrix of `IM` does beyond `M` joins the error box.

## Inputs
* `M` – stored matrix
* `IM` – interval matrix of the exact one
* `Z` – zonotope

## Output
* zonotope with the center and the generators of `M Z`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `M Z` with the error box widened by `(IM - M) Z`. -/
def Zonotope.mtimesNear (M : Mat 𝕋 m n) (IM : Interval (Mat 𝕋 m n)) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  let D : Interval (Mat 𝕋 m n) := ⟨fun i j => subDown (IM.inf i j) (M i j),
    fun i j => subUp (IM.sup i j) (M i j)⟩
  ((Zonotope.mtimes M Z).plus
    (Zonotope.ofError (Interval.mtimesIntervalMat D.materialiseMat Z.interval))).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
