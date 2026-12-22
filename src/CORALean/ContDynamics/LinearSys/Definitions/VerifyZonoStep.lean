module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZono
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoState

@[expose] public section

/-!
# What one step of the zonotope reach returns

`LinearSys.verifyZonoStepFloat` makes one step from a state at `t_k`: the state at `t_{k+1}`, what
the varying input adds over the step (its first order as generators, the later ones as a box), the
zonotope at the end of the step, and for a step computed in full the set over the step in the state
space with the images of both sets in the outputs. An adaptive reach reads the error of the step
off these sets.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The state after the step, the input's share and the sets, for `n` states, `m` generators of the
initial set and `q` outputs. -/
structure LinearSys.VerifyZonoStep (𝕋 : Type) (n m q : ℕ) where
  /-- The state at `t_{k+1}`. -/
  state : LinearSys.VerifyZonoState 𝕋 n m
  /-- The input over the step carried to `t_k`: the first order's generators, a box for the rest. -/
  share : List (Vec 𝕋 n) × Vec 𝕋 n
  /-- The zonotope at the end of the step, in the state space. -/
  stop : LinearSys.VerifyZono 𝕋 n
  /-- For a full step, the set over the step in the state space, its image in the outputs, and the
  image of the zonotope at the end. -/
  sets : Option (LinearSys.VerifyZono 𝕋 n × LinearSys.VerifyZono 𝕋 q × LinearSys.VerifyZono 𝕋 q)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
