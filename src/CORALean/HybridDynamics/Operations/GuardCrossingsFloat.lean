module

public import CORALean.ContSet.HPolytope.Float.Operations.FirstEquality
public import CORALean.ContSet.HPolytope.Float.Operations.Hyperplane
public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Operations.GuardCutFloat
public import CORALean.HybridDynamics.Operations.GuardGroups
public import CORALean.Specification.Instances

@[expose] public section

/-!
# `Location.guardCrossingsFloat`

The jumps out of a location from the windows of its stay, CORA's `potInt`, `guardIntersect` and the
resets. A window may meet a guard unless certainly disjoint from it; the hits of a guard are grouped
into crossings of consecutive steps (`Location.guardGroups`). For a guard that is a bare hyperplane,
`keep` drops the sets that the flow certainly does not cross into the guard; if some remain, `pin`
may replace the crossing by one set at a time it certifies. The remaining sets are cut by the guard
(`Location.guardCutFloat`) in the bases of `basis`, and the cut is mapped by the reset. A crossing
without a set or with a certainly empty cut gives no jump. Its times are the start of its first step
and the latest end of its steps, or those of `pin`.

## Inputs
* `trans` – transitions of the location
* `final` – locations that are not entered
* `method` – guard intersection
* `basis` – bases of a crossing, from the normal of the guard's first equality row and the sets
* `pin` – pinned set and times of a crossing, from the hyperplane, the set at its start, its windows
* `keep` – whether a set stays, from the hyperplane
* `X₀` – start set of the stay
* `ws` – windows of the stay

## Output
* per jump the target, the set after the reset and the bounds of its time within the stay; none for
  a guard that the method does not cut
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The pairs `(transition, window)` that may meet, those into final locations left out. -/
@[step_of Location.guardCrossingsFloat]
def Location.step_crossingHits (trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n))
    (final : L → Bool) (ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) : List (ℕ × ℕ) :=
  trans.zipIdx.flatMap fun (e, g) =>
    if final e.target then [] else ws.zipIdx.filterMap fun (w, j) =>
      if IsDisjoint.isDisjoint e.guard w.set then none else some (g, j)

/-- The set at the start of the window `j`: the start set, or the end set of the window before. -/
@[step_of Location.guardCrossingsFloat]
def Location.step_crossingStart (X₀ : ZonoBundle (Vec 𝕋 n))
    (ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) (j : ℕ) : ZonoBundle (Vec 𝕋 n) :=
  match j with
  | 0 => X₀
  | j + 1 => (ws[j]?.map FlowWindow.stop).getD X₀

/-- The sets of a crossing that are cut, and the bounds of its time. -/
@[step_of Location.guardCrossingsFloat]
def Location.step_crossingSets
    (pin : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋 →
      List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) → Option (ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋))
    (keep : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → Bool) (hyp : Option (Vec 𝕋 n × 𝕋))
    (P₀ : ZonoBundle (Vec 𝕋 n)) (w₀ : FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)
    (wr : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) : List (ZonoBundle (Vec 𝕋 n)) × 𝕋 × 𝕋 :=
  let all := (w₀ :: wr).map FlowWindow.set
  let stop := wr.foldl (fun t w => maximum t w.stopUp) w₀.stopUp    -- the latest end
  match hyp with
  | none => (all, w₀.startDown, stop)
  | some (nv, γ) => match all.filter (keep nv γ) with
    | [] => ([], w₀.startDown, stop)                                -- no set crosses
    | kept => match pin nv γ P₀ w₀ wr with
      | some (P, lo, hi) => ([P], lo, hi)
      | none => (kept, w₀.startDown, stop)

/-- `W Z + w` for every member `Z`. -/
@[step_of Location.guardCrossingsFloat]
def Location.step_crossingReset (e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (zB : ZonoBundle (Vec 𝕋 n)) : ZonoBundle (Vec 𝕋 n) :=
  ZonoBundle.ofList ((List.ofFn zB.Z).map fun Z =>
    (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) e.W Z).plus (Zonotope.point e.w))

/-- The jump of one crossing `(transition, windows)`, none for an empty cut; none at the outer level
where the guard is not cut. -/
@[step_of Location.guardCrossingsFloat]
def Location.step_crossingJump (trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n))
    (method : GuardMethod)
    (basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n))
    (pin : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋 →
      List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) → Option (ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋))
    (keep : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → Bool) (X₀ : ZonoBundle (Vec 𝕋 n))
    (ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) (grp : ℕ × List ℕ) :
    Option (Option (L × ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋)) :=
  match trans[grp.1]?, grp.2, grp.2.filterMap fun j => ws[j]? with
  | some e, j₀ :: _, w₀ :: wr =>
    let hyp := e.guard.hyperplane?
    let sets := Location.step_crossingSets pin keep hyp (Location.step_crossingStart X₀ ws j₀) w₀ wr
    match sets.1 with
    | [] => some none                                               -- no set crosses
    | R₀ :: Rs =>
      -- the bases take the normal of an equality row beside inequalities too
      let nv := e.guard.firstEquality?.map Prod.fst
      match Location.guardCutFloat method (basis nv (R₀ :: Rs)) R₀ Rs e.guard with
      | none => none
      | some none => some none                                      -- a certainly empty cut
      | some (some zB) => some (some (e.target, Location.step_crossingReset e zB, sets.2))
  | _, _, _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The jumps from the windows `ws` of a stay from `X₀`, with the bounds of their times. -/
def Location.guardCrossingsFloat
    (trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)) (final : L → Bool)
    (method : GuardMethod)
    (basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n))
    (pin : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋 →
      List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) → Option (ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋))
    (keep : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → Bool) (X₀ : ZonoBundle (Vec 𝕋 n))
    (ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) :
    Option (List (L × ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋)) :=
  ((Location.guardGroups (Location.step_crossingHits trans final ws)).mapM
    (Location.step_crossingJump trans method basis pin keep X₀ ws)).map fun js => js.filterMap id

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
