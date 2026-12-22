module

public import CORALean.HybridDynamics.Definitions.HybridSoundOptions
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.HybridDynamics.Operations.CheckFlowFloat
public import CORALean.HybridDynamics.Operations.GuardCrossingsFloat
public import CORALean.HybridDynamics.Operations.HybridVisitFloat
public import CORALean.HybridDynamics.Operations.InputSetFloat
public import CORALean.HybridDynamics.Operations.LinearTubeFloat
public import CORALean.HybridDynamics.Operations.LocationGuardOrientFloat
public import CORALean.HybridDynamics.Operations.PinCrossingFloat

@[expose] public section

/-!
# `Location.soundVisitFloat`

The visit of a location with a linear flow (`hybridVisitFloat`): the windows of the stay from the
entry's bundle, up to the first one outside of the invariant (`LinearSys.tubeFloat`), and the jumps
from them (`Location.guardCrossingsFloat`), a crossing pinned by its speed where it is
(`Location.pinCrossingFloat`). With `checkFlow`, a set of a crossing is dropped if one of its
members certainly flows into the invariant.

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
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether a set may cross the hyperplane `nv·x = γ` out of the invariant: no row of the invariant
orients it, or the flow of no member is certainly inward. -/
@[step_of Location.soundVisitFloat]
def Location.step_visitKeep (ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (nv : Vec 𝕋 n) (γ : 𝕋) (R : ZonoBundle (Vec 𝕋 n)) : Bool :=
  match ℓ.guardOrientFloat? nv γ with
  | none => true
  | some (c, d) => (List.ofFn R.Z).all fun Z => !(ℓ.checkFlowFloat c d [Z]).isEmpty


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows and the jumps of the stay from the entry `p`, in the location `ℓ` named `l`. -/
def Location.soundVisitFloat (ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (options : HybridSoundOptions L 𝕋 n) (l : L) (idx : ℕ)
    (p : HybridEntry L (ZonoBundle (Vec 𝕋 n)) 𝕋) :
    Option (List (HybridWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) ×
      List (HybridEntry L (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  let Δt := options.Δt l
  let V := ℓ.inputSetFloat                                          -- B U ⊕ c ⊕ E W
  hybridVisitFloat (LinearSys.tubeFloat ℓ.dynamics.A V (options.cert l) options.speed
      (fun R => IsDisjoint.isDisjoint ℓ.inv R) Δt options.ρ)
    (Location.guardCrossingsFloat ℓ.trans options.final options.method (options.basis l)
      (fun nv γ => Location.pinCrossingFloat ℓ.dynamics.A V nv γ Δt)
      fun nv γ R => !options.checkFlow || ℓ.step_visitKeep nv γ R)
    options.tFinal Δt idx p

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
