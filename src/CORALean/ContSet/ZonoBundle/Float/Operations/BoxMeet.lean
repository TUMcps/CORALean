module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle

@[expose] public section

/-!
# `ZonoBundle.boxMeet`

A box of a bundle, or of an image of it, from a box `f Z` per member: the bundle is the intersection
of its members, so the boxes are intersected. The box is the origin's for a bundle without members,
which its users refuse.

## Inputs
* `f` – box of a member
* `zB` – bundle

## Output
* the intersection of the boxes of the members
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes `f` of the members of the bundle, intersected in order. -/
def ZonoBundle.boxMeet (f : Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 m)) (zB : ZonoBundle (Vec 𝕋 n)) :
    Interval (Vec 𝕋 m) :=
  match (List.ofFn zB.Z).map fun Z => (f Z).materialise with
  | [] => Interval.origin m                                         -- (no member)
  | I :: Is => Is.foldl (fun J K => (J.intersection K).materialise) I

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
