module

public import CORALean.ContSet.HPolytope.Float.Operations.AbsorbRounding
public import CORALean.ContSet.HPolytope.Float.Operations.Basic
public import CORALean.ContSet.HPolytope.Float.Operations.ScaleRowsDiv
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `HPolytope.normalizeRows` over a floating-point scalar

CORA's `@polytope/normalizeConstraints` at the types `'A'` and `'Ae'`: every inequality row and
every equality row is divided by its 2-norm. On the stored floats the divisor
is `‖aᵢ‖₂` rounded up by `p` Newton steps, or `1` for a row whose norm is not
certified positive (CORA leaves a zero row alone), and `scaleRowsDiv` divides every entry once, as
CORA.cpp's `priv_normalize_rows`, paying the rounding on the right-hand side over the box `dom`.
A polytope whose box is certified empty keeps its equalities; one with a box has it folded into
the rows first (`absorbRounding`), the equalities written as inequality pairs.

## Inputs
* `p` – natural number
* `P` – H-polytope
* `dom` – domain interval

## Output
* every row divided by `‖row‖₂` rounded up, the rounding moved to the right-hand sides
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.5
-- Written:       12-October-2026
-- Last update:   15-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `‖a‖₂` rounded up where it is certified positive, else `1`. -/
@[step_of HPolytope.normalizeRows]
def HPolytope.step_rowDivisor (p : ℕ) (a : Vec 𝕋 n) : 𝕋 :=
  let r := sqrtUp p ((List.finRange n).foldl (fun s j => addUp s (mulUp (a j) (a j))) zero)
  if ltStrict zero r then r else one


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every row divided by `‖row‖₂` rounded up, the rounding moved to the right-hand sides. -/
def HPolytope.normalizeRows (p : ℕ) (P : HPolytope 𝕋 (Vec 𝕋 n)) (dom : Interval (Vec 𝕋 n)) :
    HPolytope 𝕋 (Vec 𝕋 n) :=
  -- the rows as stored when the box is certified empty, else with the box folded in
  let Q := if P.isErrFree then P else P.absorbRounding
  Q.scaleRowsDiv (fun i => HPolytope.step_rowDivisor p (Q.A i))
    (fun i => HPolytope.step_rowDivisor p (Q.Ae i)) dom

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
