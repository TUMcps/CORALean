module

public import CORALean.ContSet.Taylm.Float.Operations.ComposeLagrange
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.elemLagrange`

An elementary function of a Taylor model as CORA.cpp's `Taylm::sin`, `cos`, `tan`, `exp`, `log`,
`asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh` and `sqrt` compute it: the series around the
constant term and its Lagrange remainder (`Taylm.composeLagrange`), the remainder added to the
series' (`Taylm.widened`). First CORA.cpp's domain check on the hull `[h₀, h₁]` of the
expansion, `none` where it fails: `h₀ > 0` for `log` and `sqrt`, `(-1, 1)` for `asin` and
`acos`, the first pole `π (⌈(h₀ - π/2) / π⌉ + 1/2)` of `tan` above `h₁`, `0` outside the hull
for `inverse`. Bit for bit CORA.cpp's at round-to-nearest; no enclosure at a guaranteed format.

## Inputs
* `p` – the first tuning parameter of the interval functions
* `k` – the second tuning parameter of the interval functions
* `f` – the function
* `T` – Taylor model

## Output
* the model of `f(T)`, or `none` outside the domain
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- CORA.cpp's checks of the domain on the hull `H` of the expansion, in its order of operations:
`log`'s and `sqrt`'s `h₀ > 0`, `asin`'s and `acos`'s `(-1, 1)`, `tan`'s pole, `rdivide`'s
divisor. -/
@[step_of Taylm.elemLagrange]
def Taylm.step_inDomain (f : Taylm.TaylorFunction) (H : Interval 𝕋) : Bool :=
  let π := piBinary64 (𝕋 := 𝕋)
  match f with
  | .log | .sqrt => ltStrict zero H.inf
  | .asin | .acos => ltStrict (neg one) H.inf && ltStrict H.sup one
  | .tan => ltStrict H.sup (mulUp π
    (addUp (intUp ⌈ToRat.toRat (divUp (subUp H.inf (half π)) π)⌉) (half one)))
  | .inverse => ltStrict zero H.inf || ltStrict H.sup zero
  | _ => true


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.elemLagrange (p k : ℕ) (f : Taylm.TaylorFunction) (T : Taylm 𝕋 n) :
    Option (Taylm 𝕋 n) :=
  -- check inputs: the hull of the expansion lies in the domain
  if !Taylm.step_inDomain f T.expansionHull then none
  else
    -- 1. the series around the constant term and its Lagrange remainder
    let S := Taylm.composeLagrange p k f T
    -- 2. the remainder joins that of the series
    some (S.1.widened S.2)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
