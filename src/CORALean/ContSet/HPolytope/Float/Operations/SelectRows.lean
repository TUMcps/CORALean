module

public import CORALean.ContSet.HPolytope.Float.HPolytope

@[expose] public section

/-!
# A polytope of chosen rows

CORA.cpp's `Polytope::select_rows`: the inequality rows and the equality rows at the given
positions, in the given order, with their slacks, under the same error box. Nothing is computed, and
every choice of rows gives a superset.

## Inputs
* `P` – the polytope
* `rows` – positions of the inequality rows
* `eqRows` – positions of the equality rows

## Output
* the polytope of these rows
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The rows `rows` and the equality rows `eqRows` of `P`. -/
def HPolytope.selectRows (P : HPolytope 𝕋 (Vec 𝕋 n)) (rows : List (Fin P.m))
    (eqRows : List (Fin P.me)) : HPolytope 𝕋 (Vec 𝕋 n) where
  m := rows.length
  A := fun k => P.A (rows.get k)
  b := fun k => P.b (rows.get k)
  me := eqRows.length
  Ae := fun k => P.Ae (eqRows.get k)
  be := fun k => P.be (eqRows.get k)
  b_error := fun k => P.b_error (rows.get k)
  be_error := fun k => P.be_error (eqRows.get k)
  I_error := P.I_error

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
