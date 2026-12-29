module

public import Mathlib.Algebra.BigOperators.Fin
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import CORALean.Global.LinProg.HalfspaceRows
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Variables moved onto the equations of rows, over ℚ

The variables that a solver returns satisfy the rows up to rounding. They are moved so that every
equality holds exactly and every inequality that they miss, or meet up to `noise`, with equality
(`LinProg.solveQ`). Untrusted: a caller checks the result.

## Inputs
* `H` – the rows
* `noise` – how near its bound an inequality counts as met with equality
* `x` – the variables

## Output
* the moved variables, those that were given where the equations have no solution
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def repairRows (H : HalfspaceRows 𝕋) (noise : ℚ) (x : Array ℚ) : Array ℚ :=
  -- what each row misses its bound by
  let rowQ := fun (A : Array (Array 𝕋)) (r : ℕ) =>
    (List.range H.n).toArray.map fun l => ToRat.toRat ((A.getD r #[]).getD l zero)
  let miss := fun (a : Array ℚ) (b : 𝕋) =>
    ToRat.toRat b - ∑ l : Fin H.n, a.getD l 0 * x.getD l 0
  let rows := ((List.range H.be.size).map fun r =>
      let a := rowQ H.Ae r; (a, miss a (H.be.getD r zero))) ++
    -- the inequalities at their bound
    ((List.range H.b.size).map fun r =>
      let a := rowQ H.A r; (a, miss a (H.b.getD r zero))).filter fun p => (p.2 ≤ noise : Bool)
  match LinProg.solveQ (rows.map (·.1)).toArray (rows.map (·.2)).toArray H.n with
  | some d => (List.range H.n).toArray.map fun l => x.getD l 0 + d.getD l 0
  | none => x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
