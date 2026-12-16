module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# The run of the float verify of a closed loop

What CORA.cpp's `NeurNetContrSys::verify` (`verify.cpp`) decides: the first simulated run that
violates a specification (its sample and its step), whether the verdict is falsified or verified
(neither: unknown), the pieces reached and verified, the most splits of a piece, and the boxes of
the pieces in the order they are reached, of the leaves that verified and the dimension of each
cut.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The run of verify on a state space of dimension `n`. -/
structure NeurNetContrSys.VerifyRun (𝕋 : Type) (n : ℕ) where
  /-- The first violating run: its sample and its step. -/
  violation : Option (ℕ × ℕ)
  falsified : Bool
  verified : Bool
  /-- The pieces reached (the whole set counts) and verified. -/
  reached : ℕ
  verifiedPieces : ℕ
  maxSplits : ℕ
  /-- The pieces of the split in the order they are reached, as `(lo, hi)`. -/
  boxes : List (Vec 𝕋 n × Vec 𝕋 n)
  /-- The pieces that verified. -/
  leaves : List (Vec 𝕋 n × Vec 𝕋 n)
  /-- The dimension of every cut. -/
  cuts : List ℕ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
