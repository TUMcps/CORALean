module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The numbers of Adam's steps

What `SetBasedNet.adamSlopes` reads: CORA.cpp computes the powers of the decays with the platform's
`pow`, so they are given.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The numbers of Adam's steps. -/
structure SetBasedNet.AdamOptions (𝕋 : Type) where
  /-- The powers `0.9ᵗ` of the steps `t = 1, 2, …`. -/
  beta1Pow : List 𝕋
  /-- The powers `0.999ᵗ` of the steps `t = 1, 2, …`. -/
  beta2Pow : List 𝕋
  /-- `kAdamEpsilon`, Adam's floor of the step's root. -/
  adamFloor : 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
