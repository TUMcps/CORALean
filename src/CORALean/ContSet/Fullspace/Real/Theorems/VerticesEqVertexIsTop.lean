module

public import CORALean.ContSet.Fullspace.Real.Operations.Vertices
public import CORALean.ContSet.Fullspace.Real.Operations.VertexIsTop

@[expose] public section

/-!
# `Fullspace.vertexIsTop` gives the corners of `Fullspace.vertices`

## Inputs
* `O` – the whole space
* `l` – corner
* `j` – coordinate

## Hypotheses
* none

## Conclusion
* the entry is `+Inf` exactly where `vertexIsTop` is true, else `-Inf`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Fullspace.vertices_eq_vertexIsTop (O : Fullspace (n + 1)) (l : Fin (2 ^ (n + 1)))
    (j : Fin (n + 1)) :
    Fullspace.vertices O l j
      = if Fullspace.vertexIsTop (n + 1) l j then ⊤ else ⊥ := by
  rfl

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
