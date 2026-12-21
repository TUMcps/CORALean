module

public import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
public import CORALean.Global.LinProg.HalfspaceRows

@[expose] public section

/-!
# The program over a polytope in halfspace form

The rows `A x ≤ b`, `Ae x = be` of `H` (a row per right-hand side, a missing entry `zero`) and the
box `lo ≤ x ≤ up` (none where a side is unbounded) as a program of `n` variables with no cost, the
bounds as rows (`withBoundRows`).

## Inputs
* `H` – the rows of the polytope
* `lo` – the lower bounds, none where there is none
* `up` – the upper bounds, none where there is none

## Output
* the program of the polytope and the box
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The rows of `H` and the box `lo`, `up` as one program, row-major, a missing entry `zero`. -/
def ofHalfspaces (H : HalfspaceRows 𝕋) (lo up : Array (Option 𝕋)) : LinProg 𝕋 :=
  let flat := fun (A : Array (Array 𝕋)) (m : ℕ) => (List.range (m * H.n)).toArray.map fun k =>
    (A.getD (k / H.n) #[]).getD (k % H.n) zero
  let lp : LinProg 𝕋 :=
    { n := H.n, f := #[], Aineq := flat H.A H.b.size, bineq := H.b,
      Aeq := flat H.Ae H.be.size, beq := H.be, lb := #[], ub := #[] }
  lp.withBoundRows lo up

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
