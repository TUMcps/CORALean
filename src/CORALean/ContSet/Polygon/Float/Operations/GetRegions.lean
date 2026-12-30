module

public import CORALean.ContSet.Polygon.Float.Operations.Basic
public import CORALean.Global.StepOf
public import CORALean.ContSet.Polygon.Float.Operations.IsDisjoint

@[expose] public section

/-!
# `Polygon.getRegions`

CORA's `@polygon/regions`/CORA.cpp's `get_regions`: the pieces of a polygon grouped into regions.
Two pieces are in one region if a chain of pieces joins them in which each step is not proven
disjoint (`Polygon.isDisjoint`). The regions come in the order of their first pieces, the pieces
of a region in their stored order.

## Inputs
* `P` – polygon

## Output
* one polygon per region
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One more piece `p` with its index: the groups it is not proven disjoint from become one group
with it. -/
@[step_of Polygon.getRegions]
def Polygon.step_region (groups : List (List (ℕ × VPolytope (Vec 𝕋 2))))
    (p : ℕ × VPolytope (Vec 𝕋 2)) : List (List (ℕ × VPolytope (Vec 𝕋 2))) :=
  let apart : List (ℕ × VPolytope (Vec 𝕋 2)) → Bool := fun g =>
    g.all fun q => Polygon.isDisjoint (Polygon.ofPieces [q.2]) (Polygon.ofPieces [p.2])
  ((groups.filter fun g => !apart g).flatten ++ [p]) :: groups.filter apart


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The pieces grouped into regions. -/
def Polygon.getRegions (P : Polygon 𝕋) : List (Polygon 𝕋) :=
  let indexed := P.sets.zipIdx.map fun q => (q.2, q.1)
  let groups := indexed.foldl Polygon.step_region []
  -- the members in their stored order, the groups by their first member
  let sorted := groups.map fun g => g.mergeSort fun a b => decide (a.1 ≤ b.1)
  let first : List (ℕ × VPolytope (Vec 𝕋 2)) → ℕ := fun g => (g.head?.map (·.1)).getD 0
  let ordered := sorted.mergeSort fun a b => decide (first a ≤ first b)
  ordered.map fun g => Polygon.ofPieces (g.map (·.2))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
