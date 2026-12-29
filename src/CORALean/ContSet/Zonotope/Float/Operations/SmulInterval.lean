module

public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.UnitIntervalMul
public import CORALean.Global.Float.HalfRounded

@[expose] public section

/-!
# An interval of numbers times a zonotope, over a floating-point scalar

`[a, b] Z` for a scalar interval, CORA's `interval * zonotope` of a matrix zonotope with one
generator: the middle `m` of `[a, b]` times `Z`, plus `[-1, 1]` times the radius `r` times `Z`. The
factor is one number for all of `Z`, so that the result is smaller than that of the interval matrix
`[a, b] I`, which adds one generator per axis. `r` is rounded up from the stored `m`.

## Inputs
* `a` – lower end
* `b` – upper end
* `Z` – zonotope

## Output
* zonotope holding `s z` for every `s` in `[a, b]` and `z` in `Z`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `m Z ⊕ [-1, 1] ⊗ (r Z)`, `m` the middle and `r` the radius of `[a, b]`. -/
def Zonotope.smulInterval (a b : 𝕋) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let m := halfUp (addUp a b)
  let r := maximum (subUp b m) (subUp m a)
  ((Zonotope.mtimes (diagonalBlock fun _ => m) Z).plus
    (Zonotope.mtimes (diagonalBlock fun _ => r) Z).unitIntervalMul).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
