module

public import CORALean.ContSet.ConZonotope.Float.Definitions.BoxMethod

@[expose] public section

/-!
# `GuardMethod`

How the sets of a crossing are cut by a guard, CORA's `options.guardIntersect` where it encloses in
bases: `zonoGirard` bounds the cut by the guard's hyperplane by duality, `nondet` cuts the
parallelotope around all sets, `conZonotope` cuts each set, reduced to `order` first. The boxes of
the last two are computed by `box`.

## Inputs
* `order` – order of the sets before the cut
* `box` – how the cut is boxed

## Output
* the method
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The guard intersections with a proven float definition for bundles. -/
inductive GuardMethod where
  | zonoGirard
  | nondet (box : ConZonotope.BoxMethod)
  | conZonotope (order : Nat) (box : ConZonotope.BoxMethod)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
