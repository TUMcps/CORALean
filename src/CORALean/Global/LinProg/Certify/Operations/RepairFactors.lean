module

public import CORALean.Global.LinProg.ExactConZonotope
public import CORALean.Global.LinProg.Certify.Operations.SolveQ

@[expose] public section

/-!
# Factors moved onto linear equations, over ℚ

The factors that a solver returns satisfy `M x = t` up to rounding. Those within `noise` of the unit
box's faces are put on them, the others are moved so that the equations hold exactly
(`LinProg.solveQ`). Untrusted: a caller checks the result.

## Inputs
* `M` – the rows of the equations
* `t` – their right-hand sides
* `noise` – how near a face a factor counts as on it
* `x` – the factors of the solver

## Output
* the moved factors, those that were given where the equations have no solution
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def repairFactors (M : Array (Array ℚ)) (t : Array ℚ) (noise : ℚ) (x : Array ℚ) : Array ℚ :=
  -- 1. the factors near a face on it
  let y := x.map fun v => if 1 - noise ≤ v then 1 else if v ≤ noise - 1 then -1 else v
  let free := (List.range y.size).toArray.filter fun j => (|y.getD j 0| < 1 : Bool)
  -- 2. what the equations miss, met by the others
  let miss := (List.range t.size).toArray.map fun k =>
    t.getD k 0 - ∑ j : Fin y.size, ExactConZonotope.entry M k j * y.getD j 0
  let rows := (List.range t.size).toArray.map fun k =>
    free.map fun j => ExactConZonotope.entry M k j
  match LinProg.solveQ rows miss free.size with
  | some d => (List.range free.size).foldl (fun y a => y.modify (free.getD a 0) (· + d.getD a 0)) y
  | none => y

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
