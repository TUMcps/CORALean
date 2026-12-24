module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.LeadingExponent
public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's scaling of a linear program

`linprog_scale_rows`: the solver's tolerances are absolute, so every row whose largest coefficient
`c` lies outside `[1 / keep, keep]`, its right-hand side too, is multiplied by the power of two `2
^ -⌊log₂ c⌋` that brings `c` into `[1, 2)`, or by the nearest one at which the largest entry stays
finite and the smallest a normal double. No entry is rounded; a scalar that would round one keeps
the row. Costs and bounds stay, and so do the feasible set and the optimum (`scaleRows_feasible`).

## Inputs
* `lp` – program
* `keep` – largest coefficient of a row that stays

## Output
* the scaled program
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The exponent of the power of two for a row `r`, its right-hand side among them: `0` where the
largest coefficient `c` lies in `[1 / keep, keep]`, else `-ilogb c`, cut so that no entry leaves the
normal doubles. -/
@[step_of scaleRows]
def step_scaleExponent (keep : ℚ) (row : List ℚ) (b : ℚ) : ℤ :=
  let c := row.foldl (fun s x => max s |x|) 0
  if c = 0 ∨ (1 / keep ≤ c ∧ c ≤ keep) then 0 else
    let largest := max c |b|
    let smallest := (b :: row).foldl (fun s x => if x = 0 then s else min s |x|) largest
    let wanted := -leadingExponent c
    if 0 < wanted then min wanted (1023 - leadingExponent largest)
    else max wanted (min 0 (-1022 - leadingExponent smallest))

/-- `x · 2 ^ e` by doublings or halvings (`std::ldexp`). -/
@[step_of scaleRows]
def step_ldexp (e : ℤ) (x : 𝕋) : 𝕋 :=
  if e < 0 then half^[(-e).toNat] x else (fun y => addUp y y)^[e.toNat] x

/-- The exponents of the `m` rows of `A x ≤ b` with `n` columns; `0` where a scaled entry would be
rounded. -/
@[step_of scaleRows]
def step_scaleExponents (keep : ℚ) (m n : ℕ) (A : ℕ → ℕ → 𝕋) (b : Array 𝕋) : Array ℤ :=
  Array.ofFn fun i : Fin m =>
    let row := (List.range n).map (A i.val)
    let r := b.getD i zero
    let e := step_scaleExponent keep (row.map ToRat.toRat) (ToRat.toRat r)
    if (r :: row).all fun x => ToRat.toRat (step_ldexp e x) = ToRat.toRat x * 2 ^ e then e else 0


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linprog_scale_rows`: every row whose largest coefficient is outside `[1 / keep, keep]` times
a power of two. -/
def scaleRows (lp : LinProg 𝕋) (keep : ℚ) : LinProg 𝕋 :=
  let E := step_scaleExponents keep lp.rowsIneq lp.n lp.ineqAt lp.bineq
  let F := step_scaleExponents keep lp.rowsEq lp.n lp.eqAt lp.beq
  -- without variables every row stays
  let new {α : Type} (a b : α) : α := if lp.n = 0 then a else b
  { lp with
    Aineq := new lp.Aineq ((Array.range (lp.rowsIneq * lp.n)).map fun k =>
      step_ldexp (E.getD (k / lp.n) 0) (lp.ineqAt (k / lp.n) (k % lp.n)))
    bineq := new lp.bineq ((Array.range lp.rowsIneq).map fun i =>
      step_ldexp (E.getD i 0) (lp.bineq.getD i zero))
    Aeq := new lp.Aeq ((Array.range (lp.rowsEq * lp.n)).map fun k =>
      step_ldexp (F.getD (k / lp.n) 0) (lp.eqAt (k / lp.n) (k % lp.n)))
    beq := new lp.beq ((Array.range lp.rowsEq).map fun i =>
      step_ldexp (F.getD i 0) (lp.beq.getD i zero)) }

end CORALean.LinProg


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
