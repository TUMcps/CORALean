module

public import CORALean.Specification.STL.Operations.TreePolytope2stlFloat

@[expose] public section

/-!
# in, at float

CORA.cpp's `Stl::in(x, S)`: the formula of the polytope of `S` (`STL.Tree.polytope2stlFloat`).
The polytope is the conversion of the set's class, as CORA.cpp's `Polytope(S)` converts:
`Interval.hPolytope` for a box, `Zonotope.hPolytopeFacets` for a zonotope,
`ZonoBundle.hPolytopeAll` for a bundle, the polytope itself for a polytope. Nothing rounds beyond
the conversion.

## Inputs
* `toPolytope` – the conversion of the set's class
* `S` – set

## Output
* the formula of the set
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ} {σ : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Stl::in(x, S)` of CORA.cpp, the polytope of `S` by `toPolytope`. -/
def STL.Tree.inFloat (toPolytope : σ → HPolytope 𝕋 (Vec 𝕋 n)) (S : σ) : STL.Tree 𝕋 𝕋 n :=
  STL.Tree.polytope2stlFloat (toPolytope S)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
