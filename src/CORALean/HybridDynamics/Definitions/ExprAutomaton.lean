module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.HybridDynamics.Definitions.Transition

@[expose] public section

/-!
# Hybrid automata with flows given by expressions

CORA's `hybridAutomaton` with a `nonlinearSys` in its locations: every location has a flow
`ẋ = f(x, u)`, one expression per component, an input set, an invariant and its transitions, whose
resets are affine. A stay is a run of the flow in the invariant; a jump is taken where the guard
holds (`ExprAutomaton.system`).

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
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float ContSetLike


-- ========================================  MAIN TYPE  ========================================= --

/-- A location with the flow `ẋᵢ = fᵢ(x, u)`, `u ∈ U`, an invariant and transitions. -/
structure ExprLocation (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  m : ℕ
  f : Fin n → DynExpr 𝕋
  U : Zonotope (Vec 𝕋 m)
  inv : HPolytope 𝕋 (Vec 𝕋 n)
  trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)

/-- A hybrid automaton: a location for each index of `L`. -/
structure ExprAutomaton (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  loc : L → ExprLocation L 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
