module

public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Definitions.Transition
public import CORALean.HybridDynamics.Operations.GuardGroups

@[expose] public section

/-!
# `setCrossingsFloat`: the jumps out of a location, for any class of sets and guards

`Location.guardCrossingsFloat` without the parts that are special to a linear flow and a hyperplane.
A window may be left through a guard unless `miss` rules it out; the hits of a guard are grouped
into crossings of consecutive steps (`Location.guardGroups`), a crossing is cut by the guard, and
the cut is mapped by the reset. Its times are the start of its first step and the latest end of its
steps.

## Inputs
* `trans` – transitions of the location
* `final` – locations that are not entered
* `miss` – whether certainly no jump leaves a set through a guard
* `cut` – the part of the sets of a crossing in a guard; none for an empty one, none at the outer
  level on failure
* `image` – image of a set under the reset
* `ws` – windows of the stay

## Output
* per jump the target, the set after the reset and the bounds of its time within the stay; none
  where a cut fails
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {n : ℕ} {L S 𝕋 : Type} {G : ℕ → Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The pairs `(transition, window)` that may meet, those into final locations left out. -/
@[step_of setCrossingsFloat]
def step_setHits (trans : List (Transition G L 𝕋 n)) (final : L → Bool) (miss : G n → S → Bool)
    (ws : List (FlowWindow S 𝕋)) : List (ℕ × ℕ) :=
  trans.zipIdx.flatMap fun (e, g) =>
    if final e.target then [] else ws.zipIdx.filterMap fun (w, j) =>
      if miss e.guard w.set then none else some (g, j)

/-- The jump of one crossing `(transition, windows)`, none for an empty cut; none at the outer level
where the cut fails. -/
@[step_of setCrossingsFloat]
def step_setJump (trans : List (Transition G L 𝕋 n)) (cut : G n → S → List S → Option (Option S))
    (image : Transition G L 𝕋 n → S → S) (ws : List (FlowWindow S 𝕋)) (grp : ℕ × List ℕ) :
    Option (Option (L × S × 𝕋 × 𝕋)) :=
  match trans[grp.1]?, grp.2.filterMap fun j => ws[j]? with
  | some e, w₀ :: wr =>
    match cut e.guard w₀.set (wr.map FlowWindow.set) with
    | none => none
    | some none => some none                                        -- a certainly empty cut
    | some (some R) => some (some (e.target, image e R, w₀.startDown,
        wr.foldl (fun t w => maximum t w.stopUp) w₀.stopUp))        -- until the latest end
  | _, _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The jumps from the windows `ws` of a stay, with the bounds of their times. -/
def setCrossingsFloat (trans : List (Transition G L 𝕋 n)) (final : L → Bool) (miss : G n → S → Bool)
    (cut : G n → S → List S → Option (Option S)) (image : Transition G L 𝕋 n → S → S)
    (ws : List (FlowWindow S 𝕋)) : Option (List (L × S × 𝕋 × 𝕋)) :=
  ((Location.guardGroups (step_setHits trans final miss ws)).mapM
    (step_setJump trans cut image ws)).map fun js => js.filterMap id

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
