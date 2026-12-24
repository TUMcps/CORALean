module

@[expose] public section

/-!
# The roundings to binary32 of the verification

CORA.cpp's search runs in binary32: it rounds a double to nearest (a cast), and to the numbers next
to it above and below. The theorems of the verification hold for any functions here.

## Inputs
* `𝕋` – the dtype

## Output
* the type of the three roundings
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The three roundings of a scalar to a binary32 number. -/
structure SetBasedNet.Round32 (𝕋 : Type) where
  /-- To nearest, ties to even. -/
  near : 𝕋 → 𝕋
  /-- To the least binary32 number at least as large. -/
  up : 𝕋 → 𝕋
  /-- To the greatest binary32 number at most as large. -/
  down : 𝕋 → 𝕋

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
