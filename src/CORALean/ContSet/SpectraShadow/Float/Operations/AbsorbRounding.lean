module

public import CORALean.Global.BlockDiag
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.SpectraShadow.Float.SpectraShadow

@[expose] public section

/-!
# `SpectraShadow.absorbRounding`

The error box made part of the shadow: the error `e` becomes `n` further free variables, kept in
the box by the diagonal constraints `e - inf ≥ 0` and `sup - e ≥ 0` beside the old inequality,
and added to the point by identity generators. Every stored entry is a stored float, its exact
negation, `zero` or `one`, so nothing rounds, and the box left over is the origin. What it is
for: an operation that must see the whole set in the inequality (an intersection) can then work
on the nominal shadow alone.

## Inputs
* `S` – spectrahedral shadow

## Output
* the shadow with the error box turned into `n` free variables kept in the box
-/

-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.absorbRounding (S : SpectraShadow 𝕋 (Vec 𝕋 n)) : SpectraShadow 𝕋 (Vec 𝕋 n) :=
  -- a box that is the origin needs no variables: the shadow stays as it is
  if (List.finRange n).all fun i =>
      le (S.I_error.inf i) zero && le zero (S.I_error.inf i)
        && le (S.I_error.sup i) zero && le zero (S.I_error.sup i)
  then { S with I_error := Interval.origin n } else
  -- the `i`-th unit vector
  let unit : Fin n → Vec 𝕋 n := fun i r => if r = i then one else zero
  -- the box constraints `e - inf ≥ 0`, `sup - e ≥ 0`: their constants and their `e` coefficients
  let boxConst : Vec 𝕋 (n + n) := Fin.append (-S.I_error.inf) S.I_error.sup
  let boxGen : Fin n → Vec 𝕋 (n + n) := fun i => Fin.append (unit i) (-(unit i))
  -- the old matrices for the old variables, the box coefficients for the new ones
  let X : Fin (S.m + n) → Mat 𝕋 S.k S.k := Fin.append S.A fun _ _ _ => zero
  let d : Fin (S.m + n) → Vec 𝕋 (n + n) := Fin.append (fun _ _ => zero) boxGen
  { k := S.k + (n + n)
    m := S.m + n
    A₀ := blockDiag zero S.A₀ (diagonalBlock boxConst)
    A := fun l => blockDiag zero (X l) (diagonalBlock (d l))
    c := S.c
    G := Fin.append S.G unit
    I_error := Interval.origin n }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
