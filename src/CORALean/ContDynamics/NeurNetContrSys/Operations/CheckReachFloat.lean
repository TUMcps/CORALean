module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifySpec
public import CORALean.Global.StepOf
public import CORALean.Specification.Instances
public import CORALean.Specification.Operations.Check

@[expose] public section

/-!
# The specifications of a closed loop on a float run

CORA.cpp's `priv_holds_reach` over the sets of every step: each step has a window of time, computed
exactly, the set over it and the set at its end. A specification is checked on every step whose
window meets its own: on the set over the step, and at an instant that is the step's start or end on
the set at that time. A specification whose window no step meets is not satisfied, and neither is a
run without a step.

## Inputs
* `specs` – the specifications, all of which must hold
* `δs` – the durations of the steps, a list per period
* `X₀` – the set at time `0`
* `Ws` – per period the sets over and at the end of every step

## Output
* `true` if every specification is certified on every step
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The steps of one period from the time `t`: start, end, set over the step, set at its end. -/
@[step_of NeurNetContrSys.checkReachFloat]
def NeurNetContrSys.step_timedPeriod :
    ℚ → List ℚ → List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) →
      List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | t, d :: δ, S :: W => (t, t + d, S.1, S.2) :: NeurNetContrSys.step_timedPeriod (t + d) δ W
  | _, _, _ => []

/-- The steps of every period from the time `t`. -/
@[step_of NeurNetContrSys.checkReachFloat]
def NeurNetContrSys.step_timed :
    ℚ → List (List ℚ) → List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) →
      List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | t, δ :: δs, W :: Ws =>
    NeurNetContrSys.step_timedPeriod t δ W ++ NeurNetContrSys.step_timed (t + δ.sum) δs Ws
  | _, _, _ => []

/-- One step against one specification; `P` is the set at the step's start. -/
@[step_of NeurNetContrSys.checkReachFloat]
def NeurNetContrSys.step_checkStep (s : NeurNetContrSys.VerifySpec 𝕋 n) (t₀ t₁ : ℚ)
    (P I E : Zonotope (Vec 𝕋 n)) : Bool :=
  match s.window with
  | none => Specification.check s.spec I
  | some (a, b) =>
    if a ≤ t₁ ∧ t₀ ≤ b then
      if a = b ∧ a = t₀ then Specification.check s.spec P
      else if a = b ∧ a = t₁ then Specification.check s.spec E
      else Specification.check s.spec I
    else true

/-- Every step against one specification, the set at a step's start the one at the previous end. -/
@[step_of NeurNetContrSys.checkReachFloat]
def NeurNetContrSys.step_checkSteps (s : NeurNetContrSys.VerifySpec 𝕋 n) :
    Zonotope (Vec 𝕋 n) → List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) → Bool
  | _, [] => true
  | P, (t₀, t₁, I, E) :: rest =>
    NeurNetContrSys.step_checkStep s t₀ t₁ P I E && NeurNetContrSys.step_checkSteps s E rest

/-- Whether some step meets the specification's window. -/
@[step_of NeurNetContrSys.checkReachFloat]
def NeurNetContrSys.step_covered (s : NeurNetContrSys.VerifySpec 𝕋 n)
    (steps : List (ℚ × ℚ × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) : Bool :=
  match s.window with
  | none => true
  | some (a, b) => steps.any fun e => decide (a ≤ e.2.1 ∧ e.1 ≤ b)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every specification on the sets of every step of the run, from time `0`. -/
def NeurNetContrSys.checkReachFloat (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (δs : List (List ℚ))
    (X₀ : Zonotope (Vec 𝕋 n))
    (Ws : List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)))) : Bool :=
  -- 1. the steps with their windows
  let steps := NeurNetContrSys.step_timed 0 δs Ws
  -- 2. every specification met by a step and certified on each
  !steps.isEmpty && specs.all fun s =>
    NeurNetContrSys.step_covered s steps && NeurNetContrSys.step_checkSteps s X₀ steps

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
