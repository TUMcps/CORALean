module

public import CORALean.Global.StepOf
public import CORALean.Global.LinProg.Certify.Operations.FactorCheck
public import CORALean.Global.LinProg.Certify.Operations.RepairFactors

@[expose] public section

/-!
# A point in a constrained zonotope, proved by exact factors

CORA.cpp's `ConZonotope::contains` while its programs are checked. The solver's factors are repaired
over ℚ, first onto the constraints and the point, then onto the constraints alone, each with the
factors near a face as they are and on it; `true` if one of the four are factors of the set whose
point is at most `reach` from `p` in every coordinate.

## Inputs
* `S` – the set
* `reach` – how far the point may lie from the set, per coordinate
* `p` – the point
* `x` – the factors of the solver

## Output
* whether the point is proved within `reach` of the set; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `x` are factors of the set and their point is within `reach` of `p`. -/
@[step_of ExactConZonotope.memberCertified]
def ExactConZonotope.step_near (S : ExactConZonotope) (reach p x : Array ℚ) : Bool :=
  S.isFactorQ x && (List.finRange S.n).all fun i =>
    (|S.c.getD i 0 + ∑ j : Fin S.m, ExactConZonotope.entry S.G i j * x.getD j 0 - p.getD i 0|
      ≤ reach.getD i 0 : Bool)

/-- The equations of the constraints and of the point: `A x = b`, `G x = p - c`. -/
@[step_of ExactConZonotope.memberCertified]
def ExactConZonotope.step_pointRows (S : ExactConZonotope) (p : Array ℚ) :
    Array (Array ℚ) × Array ℚ :=
  ((List.range S.b.size).toArray.map (S.A.getD · #[]) ++
      (List.range S.n).toArray.map (S.G.getD · #[]),
    S.b ++ (List.range S.n).toArray.map fun i => p.getD i 0 - S.c.getD i 0)


-- =====================================  MAIN DEFINITION  ====================================== --

def ExactConZonotope.memberCertified (S : ExactConZonotope) (reach p x : Array ℚ) : Bool :=
  let full := S.step_pointRows p
  -- the candidates, in the order in which they are tried
  [full, (S.A, S.b)].any fun rows => [0, (1 : ℚ) / 2 ^ 40].any fun noise =>
    S.step_near reach p (repairFactors rows.1 rows.2 noise x)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
