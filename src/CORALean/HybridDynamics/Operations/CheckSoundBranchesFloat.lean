module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifySpec
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.Specification.Instances
public import CORALean.Specification.Operations.Check

@[expose] public section

/-!
# The specifications of a hybrid reach, CORA's verdict over the branches

Every set of every branch is checked against every specification active in the branch's location
(no location: everywhere) whose time window meets the times of the set. As CORA.cpp's
`Specification::check`, a window that does not meet the horizon is not satisfied.

## Inputs
* `specs` – per specification its locations and itself, with its window
* `tStart` – start of the horizon
* `tFinal` – end of the horizon
* `out` – branches of a hybrid reach

## Output
* `true` if every set is certified
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] [DecidableEq L]


-- =====================================  MAIN DEFINITION  ====================================== --

def HybridSoundBranch.checkFloat (specs : List (List L × NeurNetContrSys.VerifySpec 𝕋 n))
    (tStart tFinal : ℚ) (out : List (HybridSoundBranch L (ZonoBundle (Vec 𝕋 n)) 𝕋)) : Bool :=
  -- 1. every window meets the horizon
  (specs.all fun s => s.2.window.all fun w => decide (w.1 ≤ tFinal ∧ tStart ≤ w.2)) &&
  -- 2. every set against every specification of its location whose window meets its times
  out.all fun b => b.windows.all fun w => specs.all fun s =>
    !decide (s.1 = [] ∨ b.loc ∈ s.1) ||
    !(s.2.window.all fun a => decide (a.1 ≤ ToRat.toRat w.thi ∧ ToRat.toRat w.tlo ≤ a.2)) ||
    Specification.check s.2.spec w.set

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
