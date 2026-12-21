module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The dynamics trees whose model is proved

The fragment of dynamics trees on which the oracle's model (`dynModelFloat`) is proved to enclose
the real field: the states and inputs the system has, the constants, the sum, the difference, the
product, the negation, sin and cos, exp where the scalar brings its own (the series `expUp` is
sound only up to `2^p / 2`), and a nonnegative integer power whose coefficients `j ≤ k` the
scalar holds exactly (`nsmulUp j 1 = j`). Each of them is smooth on all of ℝ and each has an
interval extension sound on every box. The quotient, the root, log, tan and atan are left out:
their derivatives have poles, and their boxes are sound only away from them.

## Inputs
* `n` – the number of states
* `m` – the number of inputs

## Output
* whether the tree lies in the fragment
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The tree lies in the fragment the model is proved on. -/
def DynExpr.IsSmooth (n m : ℕ) : DynExpr 𝕋 → Prop
  | .zero | .one | .const _ => True
  | .x i => i < n
  | .u j => j < m
  | .add a b | .sub a b | .mul a b => IsSmooth n m a ∧ IsSmooth n m b
  | .neg a | .sin a | .cos a => IsSmooth n m a
  | .exp a => (elemOverride (𝕋 := 𝕋)).isSome ∧ IsSmooth n m a
  | .pow a k =>
    0 ≤ k ∧ (∀ j ≤ k.toNat, toReal (nsmulUp j (FloatOps.one : 𝕋)) = j) ∧ IsSmooth n m a
  | .div _ _ | .sqrt _ | .log _ | .tan _ | .atan _ => False

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
