module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.HybridDynamics.Definitions.ExprAutomaton
public import CORALean.HybridDynamics.Definitions.ExprSoundOptions
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.HybridDynamics.Operations.GuardCrossingsFloat
public import CORALean.HybridDynamics.Operations.HybridVisitFloat
public import CORALean.HybridDynamics.Operations.NonlinearTubeFloat

@[expose] public section

/-!
# `ExprLocation.soundVisitFloat`

The visit of a location with a nonlinear flow (`hybridVisitFloat`): the windows of the stay from the
entry's bundle by linearization, up to the first one outside of the invariant
(`NonlinearSys.FloatHessModel.tubeFloat`), and the jumps from them
(`Location.guardCrossingsFloat`). No crossing is pinned and no set of a crossing is dropped: both
need the speed of a linear flow.

## Inputs
* `ℓ` – location
* `options` – options of the reach
* `l` – name of the location
* `idx` – number of the branch
* `p` – entry of the queue

## Output
* the windows of the stay and the entries of its jumps, in the time of the run; none on failure
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows and the jumps of the stay from the entry `p`, in the location `ℓ` named `l`. -/
def ExprLocation.soundVisitFloat (ℓ : ExprLocation L 𝕋 n) (options : ExprSoundOptions L 𝕋 n) (l : L)
    (idx : ℕ) (p : HybridEntry L (ZonoBundle (Vec 𝕋 n)) 𝕋) :
    Option (List (HybridWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) ×
      List (HybridEntry L (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  hybridVisitFloat ((NonlinearSys.dynModelFloat options.p n ℓ.m ℓ.f).tubeFloat ℓ.U
      { Δt := options.Δt l, η := options.η, ρ := options.ρ } options.enlarge options.rounds
      fun R => IsDisjoint.isDisjoint ℓ.inv R)
    (Location.guardCrossingsFloat ℓ.trans options.final options.method (options.basis l)
      (fun _ _ _ _ _ => none) fun _ _ _ => true)
    options.tFinal (options.Δt l) idx p

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
