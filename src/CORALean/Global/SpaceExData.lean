module

public import CORALean.Global.ExprData

@[expose] public section

/-!
# The objects of the SpaceEx converter

A condition of an invariant, a guard or a set, the comparison of a relation, a row of a polytope,
the bounds of the variables, the split of an affine expression, and a jump and a location of an
automaton.

## Inputs
* `𝕋` – scalar

## Output
* the types
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The condition `f ≤ 0`, `f < 0` (strict) or `f = 0` (equality). -/
structure SpaceEx.Condition (𝕋 : Type) where
  f : ExprData 𝕋
  equality : Bool
  strict : Bool

/-- How the two sides of a relation compare; `always` and `never` are the words true and false. -/
inductive SpaceEx.Compare where
  | le | lt | ge | gt | eq | always | never
  deriving DecidableEq, Repr

/-- The row `a x ≤ b`, or `a x = b`. -/
structure SpaceEx.Row (𝕋 : Type) where
  a : List 𝕋
  b : 𝕋
  equality : Bool

/-- The bounds of a variable; `none` is unbounded. -/
abbrev SpaceEx.Bounds (𝕋 : Type) := Nat → Option 𝕋 × Option 𝕋

/-- A jump: the location it goes to, its label (empty: none), its guard and its reset. -/
structure SpaceEx.Jump (𝕋 : Type) where
  target : Nat
  label : String
  guard : List (SpaceEx.Condition 𝕋)
  reset : List (Nat × ExprData 𝕋)

/-- A location: its derivatives, its invariant and the jumps that leave it. -/
structure SpaceEx.Mode (𝕋 : Type) where
  flow : List (Nat × ExprData 𝕋)
  invariant : List (SpaceEx.Condition 𝕋)
  jumps : List (SpaceEx.Jump 𝕋)

/-- A split: the coefficients per variable and the constant. -/
abbrev ExprData.Split (𝕋 : Type) := List (Nat × 𝕋) × 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
