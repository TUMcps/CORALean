module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# Which errors of an activation layer get a generator

CORA.cpp's error slots (`num_approx_err`, `approx_error_order`): every neuron's error is a
generator, or the largest ones by their score, or those that are not zero (the root net of its
branch and bound of ReLU splits); the other errors go into the error box, CORA's interval center.
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The neurons of an activation layer whose errors get a generator. -/
inductive GraphSlots (𝕋 : Type) where
  /-- Every neuron, in order. -/
  | all
  /-- The `count` neurons of the largest error, times `weight` where there is one. -/
  | largest (count : ℕ) (weight : Array 𝕋)
  /-- The neurons whose error is not zero, the largest first. -/
  | nonzero
  /-- Those of `slots` among the neurons that `pass` does not carry on. -/
  | leaving (pass : Array Bool) (slots : GraphSlots 𝕋)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
