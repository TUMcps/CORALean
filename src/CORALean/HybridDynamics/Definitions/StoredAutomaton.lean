module

public import CORALean.Global.LinProg.HalfspaceRows

@[expose] public section

/-!
# The stored data of transitions and locations

What CORA.cpp's `isequal` of transitions, locations and automata compares, for affine resets, linear
flows and halfspace regions: the matrices by name, a missing one `none`, and the regions by their
rows. The names of locations are not compared, so they are not here. The systems themselves are
`Transition` and `Location`.
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}

/-- The matrices of an object in a fixed order, a missing one `none`. -/
abbrev StoredFields (𝕋 : Type) := List (Option (Σ r c : ℕ, Fin r → Fin c → 𝕋))


-- ========================================  MAIN TYPE  ========================================= --

/-- A transition: its guard, the matrices of its reset, its target and its label. -/
structure StoredTransition (𝕋 : Type) where
  /-- The guard. -/
  guard : HalfspaceRows 𝕋
  /-- The matrices of the reset. -/
  reset : StoredFields 𝕋
  /-- The number of the target, one per component of a product. -/
  target : List ℕ
  /-- The label for synchronization. -/
  label : String

/-- A location: its invariant, the matrices of its flow and its transitions. -/
structure StoredLocation (𝕋 : Type) where
  /-- The invariant. -/
  invariant : HalfspaceRows 𝕋
  /-- The matrices of the flow, the offset of the location among them. -/
  flow : StoredFields 𝕋
  /-- The transitions that leave the location. -/
  transitions : List (StoredTransition 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
