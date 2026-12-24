module

public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# The general output model of a system with inputs

CORA's `linearSysDT/computeGO` for the stored `B` and `D`, as interval matrices per time point and
input. `GOFloat` is the form with the input in state coordinates.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The maps of the initial state and the inputs to the states and outputs, as interval matrices:
`A k` holds `A^(k+1)`, `B k j` holds `A^(k-j) B` for `j ≤ k`, `C k` holds `C A^k` and `D k j` holds
`C A^(k-1-j) B` for `j < k` and `D` for `j = k`; the others are zero. -/
structure LinearSysDT.GeneralOutput (𝕋 : Type) (n m q : ℕ) where
  A : ℕ → Interval (Mat 𝕋 n n)
  B : ℕ → ℕ → Interval (Mat 𝕋 n m)
  C : ℕ → Interval (Mat 𝕋 q n)
  D : ℕ → ℕ → Interval (Mat 𝕋 q m)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
