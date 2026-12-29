module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Points of a polytope, each checked on its rows

CORA.cpp's points of a polytope in halfspace form (its vertices, its random points) while its
programs are checked: only given if every one of them holds every row, decided over the rationals.
A row counts in the units of its largest coefficient (`LinProg.rowSize`): it may be missed by `tol`
times what an error of that size in its coefficients and its offset changes.

## Inputs
* `H` – the rows of the polytope
* `tol` – the tolerance
* `P` – the points

## Output
* the points, none if one of them misses a row by more
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- How far the point `p` is beyond the row `aᵀx ≤ b`, and what a tolerance of one allows. -/
@[step_of HalfspaceRows.pointsCertified]
def HalfspaceRows.step_excess (n : ℕ) (a : Array 𝕋) (b : 𝕋) (p : Array 𝕋) : ℚ × ℚ :=
  let sum := fun (f : ℕ → ℚ) => ∑ j : Fin n, f j
  let size := LinProg.rowSize n a
  (sum (fun j => ToRat.toRat (a.getD j zero) * ToRat.toRat (p.getD j zero)) - ToRat.toRat b,
    max size |ToRat.toRat b| + size * sum fun j => |ToRat.toRat (p.getD j zero)|)

/-- Whether the point holds every row, an equality both ways. -/
@[step_of HalfspaceRows.pointsCertified]
def HalfspaceRows.step_holds (H : HalfspaceRows 𝕋) (t : ℚ) (p : Array 𝕋) : Bool :=
  (List.range H.A.size).all (fun i =>
    let e := step_excess H.n (H.A.getD i #[]) (H.b.getD i zero) p
    (e.1 ≤ t * e.2 : Bool)) &&
  (List.range H.Ae.size).all fun i =>
    let e := step_excess H.n (H.Ae.getD i #[]) (H.be.getD i zero) p
    (|e.1| ≤ t * e.2 : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def HalfspaceRows.pointsCertified (H : HalfspaceRows 𝕋) (tol : 𝕋) (P : Array (Array 𝕋)) :
    Option (Array (Array 𝕋)) :=
  if P.all (H.step_holds (ToRat.toRat tol)) then some P else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
