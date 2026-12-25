module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# `GuardedName`, the activations whose range may be refused

CORA.cpp's inverse, softplus (sharpness 1), root and inverse square root layers, by name. Unlike
those of `ActivationName`, their range on a box of floats is computed only where the box passes a
check of its signs.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- An activation whose range may be refused. -/
inductive GuardedName where
  | inverse | softplus | root | invSqrtRoot

/-- The function of the name. -/
noncomputable def GuardedName.fn : GuardedName → ℝ → ℝ
  | .inverse, t => 1 / t
  | .softplus, t => Real.log (1 + Real.exp t)
  | .root, t => Real.sqrt t
  | .invSqrtRoot, t => (Real.sqrt t)⁻¹

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
