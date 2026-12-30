module

public import CORALean.Specification.STL.Definitions.TimeAt

@[expose] public section

/-!
# Small definitions of the temporal logic

The real times a `TimeAt` stands for: the one point, or the times of the window.

## Inputs
* none

## Output
* the set of times
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ====================================  `STL.IsStepWindow`  ==================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A window `[a, b]` of whole numbers of at most `N` steps, `a ≤ b`. -/
def STL.IsStepWindow (N : ℕ) (a b : 𝕋) : Prop :=
  (∃ k : ℕ, k ≤ N ∧ toReal a = k) ∧ (∃ k : ℕ, k ≤ N ∧ toReal b = k) ∧ toReal a ≤ toReal b


-- =====================================  `STL.TimeAt.set`  ===================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The times a `TimeAt` stands for. -/
def STL.TimeAt.set : STL.TimeAt 𝕋 → Set ℝ
  | .point t => {toReal t}
  | .window I => I.set

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
