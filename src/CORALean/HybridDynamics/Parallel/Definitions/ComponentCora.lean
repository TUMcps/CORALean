module

public import CORALean.HybridDynamics.Parallel.Definitions.TransitionCora

@[expose] public section

/-!
# `ParallelHybridAutomaton.ComponentCora`: a component as CORA.cpp's merge reads it

What CORA.cpp's `ParallelHybridAutomaton::merge_flows` and `merge_transition_sets` read of one
component in its location of the tuple, at a float scalar: its states `stateBind` in the joint
state, the source of each of its input slots (`(none, a)` global input `a`, `(some c, l)` output `l`
of component `c`), its output matrix `C` (the identity if the flow has none), the linear flow
`x' = A x + B u + c`, its number of locations, its location in the tuple, the labels of the
transitions of all its locations, and the transitions of its location: a polytope guard in
halfspace form, a linear reset `x ↦ A x + B u + c`, the target and the label (`""` none).

## Inputs
* `𝕋` – the scalar
* `N` – the joint state dimension

## Output
* the type of a component in its location
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A component of a parallel automaton in its location, as CORA.cpp's merges read it. -/
structure ParallelHybridAutomaton.ComponentCora (𝕋 : Type) (N : ℕ) where
  n : ℕ
  stateBind : Fin n → Fin N
  binds : List (Option ℕ × ℕ)
  p : ℕ
  C : Mat 𝕋 p n
  m : ℕ
  A : Mat 𝕋 n n
  B : Mat 𝕋 n m
  c : Vec 𝕋 n
  locations : ℕ
  location : ℕ
  labels : List String
  trans : List (ParallelHybridAutomaton.TransitionCora 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
