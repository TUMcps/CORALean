module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# What the splits of verify return

The verdict of `verifySplitFloat`, the number of pieces reached, the boxes of the pieces that
verified, and the state of the choice of the cuts.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- What the splits return. -/
structure NeurNetContrSys.SplitRun (𝕋 : Type) (n : ℕ) (σ : Type) where
  verified : Bool
  /-- The pieces reached, the whole set among them. -/
  reached : ℕ
  /-- The boxes of the pieces that verified, in the order they are reached. -/
  leaves : List (Vec 𝕋 n × Vec 𝕋 n)
  /-- The state of the cuts. -/
  state : σ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
