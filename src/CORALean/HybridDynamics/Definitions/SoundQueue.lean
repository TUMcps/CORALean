module

@[expose] public section

/-!
# The records of the reach queue `soundQueueFloat`

A set with the times it is reached at, the entry of a set into a location, the branch that a visit
of the location leaves, and the rule that visits an entry. The sets are of any class `S`, the times
are of the scalar, the lower one rounded down and the upper one rounded up.

## Inputs
* `S` – set class
* `L` – location type
* `𝕋` – scalar type

## Output
* the window, the entry, the branch and the visit
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A set and the times `[tlo, thi]` its states are reached at. -/
structure HybridWindow (S 𝕋 : Type) where
  set : S
  tlo : 𝕋
  thi : 𝕋

/-- A set waiting for its location: the times `[tlo, thi]` it is entered at, and the number of the
branch that produced it. -/
structure HybridEntry (L S 𝕋 : Type) where
  loc : L
  set : S
  tlo : 𝕋
  thi : 𝕋
  parent : Option Nat

/-- What a visit of an entry leaves: the location, the producing branch, the sets of the stay. -/
structure HybridSoundBranch (L S 𝕋 : Type) where
  loc : L
  parent : Option Nat
  windows : List (HybridWindow S 𝕋)

/-- The visit of an entry, given the number of its branch: the sets of its stay and the entries of
its jumps, none on failure. -/
abbrev HybridVisit (L S 𝕋 : Type) :=
  Nat → HybridEntry L S 𝕋 → Option (List (HybridWindow S 𝕋) × List (HybridEntry L S 𝕋))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
