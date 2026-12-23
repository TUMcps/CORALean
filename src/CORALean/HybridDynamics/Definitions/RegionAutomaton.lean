module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.HybridDynamics.Definitions.GuardRegion
public import CORALean.HybridDynamics.Definitions.Transition

@[expose] public section

/-!
# Hybrid automata with flows given by expressions and level sets as guards

`ExprAutomaton` with a `GuardRegion` for every invariant and guard, a polytope or a level set.

## Inputs
* `m` – number of the inputs of a location
* `f` – flow of a location, an expression per component
* `U` – input set of a location
* `inv` – invariant of a location
* `trans` – transitions out of a location

## Output
* the locations and the automaton
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- A location with the flow `ẋᵢ = fᵢ(x, u)`, `u ∈ U`, an invariant and transitions. -/
structure RegionLocation (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  m : ℕ
  f : Fin n → DynExpr 𝕋
  U : Zonotope (Vec 𝕋 m)
  inv : GuardRegion 𝕋 n
  trans : List (Transition (GuardRegion 𝕋) L 𝕋 n)

/-- A hybrid automaton: a location for each index of `L`. -/
structure RegionAutomaton (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  loc : L → RegionLocation L 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
