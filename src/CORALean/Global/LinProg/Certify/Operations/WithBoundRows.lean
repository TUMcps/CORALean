module

public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The bounds of a program written as rows

`lp` with the bounds `lo` and `up` (none where a side is unbounded) appended to its inequality rows,
`-xⱼ ≤ -loⱼ` and `xⱼ ≤ upⱼ`, and no `lb` or `ub`. Its feasible set is the program with those
bounds. A scalar with a guarantee has no infinity (`divUp one zero` is a finite number there), so
`lb` and `ub` cannot say that one side of one variable is unbounded: every entry of them is a bound
(`isFiniteBound`). A program with some bounds missing is handed to the solver and to `certify` this
way.

## Inputs
* `lp` – the program, its `lb` and `ub` ignored
* `lo` – the lower bounds, none where there is none
* `up` – the upper bounds, none where there is none

## Output
* the program with the bounds as rows
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The bound rows `(j, s, r)`, `s xⱼ ≤ r`: the lower sides `-xⱼ ≤ -loⱼ`, then the upper sides
`xⱼ ≤ upⱼ`. -/
@[step_of withBoundRows]
def step_boundRows (n : ℕ) (lo up : Array (Option 𝕋)) : Array (ℕ × 𝕋 × 𝕋) :=
  ((List.range n).filterMap (fun j => (lo.getD j none).map fun l => (j, neg one, neg l)) ++
    (List.range n).filterMap (fun j => (up.getD j none).map fun u => (j, one, u))).toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `lp`'s rows and the bounds `lo`, `up` as rows, without `lb` and `ub`. -/
def withBoundRows (lp : LinProg 𝕋) (lo up : Array (Option 𝕋)) : LinProg 𝕋 :=
  let B := step_boundRows lp.n lo up
  let m := lp.rowsIneq
  -- row `i` is `lp`'s row `i` for `i < m`, else the bound row `i - m`
  { lp with
    Aineq := (List.range ((m + B.size) * lp.n)).toArray.map (fun k =>
      if k / lp.n < m then lp.ineqAt (k / lp.n) (k % lp.n)
      else match B[k / lp.n - m]? with
        | some (c, s, _) => if k % lp.n = c then s else zero
        | none => zero),
    bineq := (List.range (m + B.size)).toArray.map (fun i =>
      if i < m then lp.bineq.getD i zero
      else match B[i - m]? with | some (_, _, r) => r | none => zero),
    lb := #[], ub := #[] }

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
