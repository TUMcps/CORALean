module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# The input solution of a step of a parametric system

The three sets `priv_inputSolution` returns: the input solution over the step, its part from the
constant input, and the curvature of the constant input, each in floats.

None: the sets are CORA's `Rinput`, `Rtrans` and `inputCorr`, not a type of a publication.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The input solution of a step, its constant part and the curvature of the constant input. -/
structure LinParamSys.InputSeries (𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  input : Zonotope (Vec 𝕋 n)
  trans : Zonotope (Vec 𝕋 n)
  correction : Zonotope (Vec 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
