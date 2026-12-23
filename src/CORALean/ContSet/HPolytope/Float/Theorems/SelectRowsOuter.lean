module

public import CORALean.ContSet.HPolytope.Float.Operations.SelectRows
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff

@[expose] public section

/-!
# Dropping rows never shrinks a polytope

Every point of `P` is a point of `P.selectRows rows eqRows`, whatever rows are chosen.

## Inputs
* `P` – the polytope
* `rows` – positions of the inequality rows
* `eqRows` – positions of the equality rows

## Hypotheses
* none

## Conclusion
* `P` is inside the polytope of the chosen rows
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.selectRows_outer (P : HPolytope 𝕋 (Vec 𝕋 n)) (rows : List (Fin P.m))
    (eqRows : List (Fin P.me)) :
    P.toSet ⊆ (P.selectRows rows eqRows).toSet := by
  -- the box is kept, and a nominal point satisfies each chosen row
  refine Set.add_subset_add_right fun x hx => ?_
  have h := HPolytope.mem_nominal_iff.1 hx
  exact HPolytope.mem_nominal_iff.2 ⟨fun k => h.1 (rows.get k), fun k => h.2 (eqRows.get k)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
