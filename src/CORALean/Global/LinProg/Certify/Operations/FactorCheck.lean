module

public import CORALean.Global.LinProg.ExactConZonotope

@[expose] public section

/-!
# Whether numbers are factors of a constrained zonotope, exactly

The check of every certificate below: `x` in the unit box and on every constraint, in exact
arithmetic (`ExactConZonotope.isFactorQ_iff`).

## Inputs
* `S` – the set
* `x` – the factors, a missing one `0`

## Output
* whether they are factors of the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def ExactConZonotope.isFactorQ (S : ExactConZonotope) (x : Array ℚ) : Bool :=
  -- the unit box, then every constraint
  (List.finRange S.m).all (fun j => (|x.getD j 0| ≤ 1 : Bool)) &&
    (List.range S.b.size).all fun k =>
      (∑ j : Fin S.m, ExactConZonotope.entry S.A k j * x.getD j 0 = S.b.getD k 0 : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
