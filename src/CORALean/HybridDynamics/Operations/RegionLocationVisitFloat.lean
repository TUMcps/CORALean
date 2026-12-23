module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.HybridDynamics.Definitions.RegionAutomaton
public import CORALean.HybridDynamics.Definitions.RegionOptions
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import CORALean.HybridDynamics.Operations.GuardRegionCutFloat
public import CORALean.HybridDynamics.Operations.GuardRegionMissFloat
public import CORALean.HybridDynamics.Operations.HybridVisitFloat
public import CORALean.HybridDynamics.Operations.PolyTubeFloat
public import CORALean.HybridDynamics.Operations.SetCrossingsFloat

@[expose] public section

/-!
# `RegionLocation.visitFloat`

The visit of a location with a nonlinear flow and polytopes or level sets as invariant and guards
(`hybridVisitFloat`): the windows of the stay from the entry's polynomial zonotope, up to the first
one outside of the invariant (`polyTubeFloat`), and the jumps from them (`setCrossingsFloat`), each
crossing cut by its guard (`GuardRegion.cutFloat`).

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
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `W S + w`. -/
@[step_of RegionLocation.visitFloat]
def RegionLocation.step_image (e : Transition (GuardRegion 𝕋) L 𝕋 n) (S : PolyZonotope (Vec 𝕋 n)) :
    PolyZonotope (Vec 𝕋 n) :=
  Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒫𝒵[𝕋]) e.W S ⊞ (Interval.point e.w).zonotope.ofIndep


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows and the jumps of the stay from the entry `p`, in the location `ℓ` named `l`. -/
def RegionLocation.visitFloat (ℓ : RegionLocation L 𝕋 n) (options : RegionOptions L 𝕋 n) (l : L)
    (idx : ℕ) (p : HybridEntry L (PolyZonotope (Vec 𝕋 n)) 𝕋) :
    Option (List (HybridWindow (PolyZonotope (Vec 𝕋 n)) 𝕋) ×
      List (HybridEntry L (PolyZonotope (Vec 𝕋 n)) 𝕋)) :=
  let miss := GuardRegion.missFloat (𝕋 := 𝕋) (n := n) options.p options.k options.roots
  hybridVisitFloat ((NonlinearSys.dynModelFloat options.p n ℓ.m ℓ.f).polyTubeFloat ℓ.U
      { Δt := options.Δt l, η := options.η, ρ := options.ρ } options.step options.enlarge
      options.rounds options.order (miss ℓ.inv))
    (fun _ ws => setCrossingsFloat ℓ.trans options.final miss
      (GuardRegion.cutFloat options.p options.k options.roots options.tol options.order
        options.method (options.basis l)) RegionLocation.step_image ws)
    options.tFinal (options.Δt l) idx p

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
