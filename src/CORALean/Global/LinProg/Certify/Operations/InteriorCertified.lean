module

public import CORALean.Global.StepOf
public import CORALean.Global.LinProg.Certify.Operations.FactorCheck
public import CORALean.Global.LinProg.Certify.Operations.RepairFactors

@[expose] public section

/-!
# An interior point of a constrained zonotope, proved by factors

CORA.cpp's `ConZonotope::is_full_dim` while its programs are checked. Factors `y` of the set, and
for every coordinate a direction `d` of the factors off the faces of the unit box, with `A d = 0`
and `G d = eᵢ`: moving `y` along them moves the point in every direction. A set so thin that a step
of `tol` along a direction leaves the unit box is refused.

## Inputs
* `S` – the set
* `tol` – the thickness that is refused
* `x` – factors about the middle of the set, of the solver

## Output
* whether an interior point is proved; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The factors that are off the faces of the unit box. -/
@[step_of ExactConZonotope.interiorCertified]
def ExactConZonotope.step_free (S : ExactConZonotope) (y : Array ℚ) : Array ℕ :=
  (List.range S.m).toArray.filter fun j => (|y.getD j 0| < 1 : Bool)

/-- A direction of the free factors that keeps the constraints and moves the point along `eᵢ`. -/
@[step_of ExactConZonotope.interiorCertified]
def ExactConZonotope.step_direction (S : ExactConZonotope) (y : Array ℚ) (i : ℕ) : Array ℚ :=
  let free := S.step_free y
  let rows := ((List.range S.b.size).toArray.map (S.A.getD · #[]) ++
    (List.range S.n).toArray.map (S.G.getD · #[])).map fun row => free.map fun j => row.getD j 0
  let t := (Array.replicate S.b.size 0) ++
    (List.range S.n).toArray.map fun k => if k = i then (1 : ℚ) else 0
  match LinProg.solveQ rows t free.size with
  | some d => (List.range free.size).foldl (fun e a => e.set! (free.getD a 0) (d.getD a 0))
      (Array.replicate S.m 0)
  | none => #[]

/-- Whether `d` keeps the constraints, moves the point along `eᵢ`, moves no factor on a face, and
leaves every factor in the unit box after a step of `tol`. -/
@[step_of ExactConZonotope.interiorCertified]
def ExactConZonotope.step_moves (S : ExactConZonotope) (tol : ℚ) (y : Array ℚ) (i : ℕ)
    (d : Array ℚ) : Bool :=
  (List.range S.b.size).all (fun k =>
    (∑ j : Fin S.m, ExactConZonotope.entry S.A k j * d.getD j 0 = 0 : Bool)) &&
  (List.finRange S.n).all (fun k => (∑ j : Fin S.m, ExactConZonotope.entry S.G k j * d.getD j 0 =
    if k.val = i then 1 else 0 : Bool)) &&
  (List.finRange S.m).all fun j =>
    (d.getD j 0 = 0 ∨ |y.getD j 0| < 1 : Bool) && (|y.getD j 0| + tol * |d.getD j 0| ≤ 1 : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def ExactConZonotope.interiorCertified (S : ExactConZonotope) (tol : ℚ) (x : Array ℚ) : Bool :=
  -- 1. the solver's factors on the constraints
  let y := repairFactors S.A S.b ((1 : ℚ) / 2 ^ 30) x
  -- 2. factors of the set, and a direction per coordinate
  S.isFactorQ y && (List.finRange S.n).all fun i => S.step_moves tol y i (S.step_direction y i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
