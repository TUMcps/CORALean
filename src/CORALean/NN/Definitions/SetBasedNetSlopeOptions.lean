module

public import CORALean.NN.Definitions.SetBasedNetAdamOptions

@[expose] public section

/-!
# The options of the bounding `zonotope-alpha`

What `SetBasedNet.crownBounding` reads of CORA.cpp's `NnVerifyOptions`: CROWN's backward bound of
the check (`backward_bound`) and the ascent of the ReLU slopes on the sets still open
(`alpha_method`, `alpha_iterations`, `alpha_step_size`, `alpha_patience`), with the numbers of its
Adam steps. None of them bears on soundness.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of the bounding `zonotope-alpha`. -/
structure SetBasedNet.SlopeOptions (𝕋 : Type) extends SetBasedNet.AdamOptions 𝕋 where
  /-- `backward_bound`: CROWN's bound of the rows the zonotope leaves open. -/
  backward : Bool
  /-- `alpha_method` `"crown"`, the lower slopes of CROWN's lines per row; else `"zonotope"`, the
  slopes of the zonotope's lines. -/
  crown : Bool
  /-- `alpha_iterations`, the steps of the ascent at most; `0`: none (`"conzonotope"`). -/
  steps : ℕ
  /-- `alpha_step_size`, Adam's step on the slopes in `[0, 1]`. -/
  step : 𝕋
  /-- `alpha_patience`, the steps without a newly excluded polytope before the ascent
  `"zonotope"` stops. -/
  patience : ℕ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
