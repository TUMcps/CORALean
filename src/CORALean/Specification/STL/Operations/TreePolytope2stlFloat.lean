module

public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.Global.Float.Interfaces
public import CORALean.Specification.STL.Operations.Basic
public import CORALean.Specification.STL.Operations.TreeConjoin

@[expose] public section

/-!
# polytope2stl, at float, in CORA.cpp's order

CORA.cpp's `Stl::polytope2stl`: the rows of `A x <= b`, then of `Ae x <= be`, then of
`Ae x >= be` (`step_halfspace2setFloat` each), conjoined from the left; `true` without rows.
`STL.Tree.polytope2stl` interleaves the two halves of each equality instead. The slacks of the
float polytope (`b_error`, `be_error`, `I_error`) are not part of the formula, as CORA.cpp's
polytope has none; nothing rounds.

## Inputs
* `P` – polytope

## Output
* the formula of the polytope
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `aux_row(x, a, c, below)` of CORA.cpp's `polytope2stl`: the row `a x <= c` (or `>=`). -/
@[step_of STL.Tree.polytope2stlFloat]
def STL.Tree.step_halfspace2setFloat (below : Bool) (a : Fin n → 𝕋) (c : 𝕋) : STL.Tree 𝕋 𝕋 n :=
  -- each nonzero entry, compared as C++ compares doubles: the variable for a 1, else the product
  let eq (x y : 𝕋) : Bool := ExactLe.le x y && ExactLe.le y x
  let term (j : Fin n) : STL.Expr 𝕋 n :=
    if eq (a j) FloatOps.one then .var j else STL.Expr.times (.num (a j)) (.var j)
  let lhs := (List.finRange n).foldl (fun acc j =>
    if eq (a j) FloatOps.zero then acc else some (acc.elim (term j) (STL.Expr.plus · (term j))))
    none
  -- the comparison, or the truth value of 0 <= c for a row of zeros
  match lhs with
  | some e => .cmp (if below then .le else .ge) e (.num c)
  | none =>
    if (if below then ExactLe.le FloatOps.zero c else ExactLe.le c FloatOps.zero) then .tt else .ff


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Stl::polytope2stl(x, P)` of CORA.cpp. -/
def STL.Tree.polytope2stlFloat (P : HPolytope 𝕋 (Vec 𝕋 n)) : STL.Tree 𝕋 𝕋 n :=
  -- 1. the inequality rows, then each equality row as <=
  let row := STL.Tree.step_halfspace2setFloat (n := n)
  let below := (List.finRange P.m).map (fun i => row true (fun j => P.A i j) (P.b i)) ++
    (List.finRange P.me).map fun i => row true (fun j => P.Ae i j) (P.be i)
  -- 2. the equality rows as >=
  let above := (List.finRange P.me).map fun i => row false (fun j => P.Ae i j) (P.be i)
  -- 3. their conjunction; true without rows
  STL.Tree.conjoin (below ++ above)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
