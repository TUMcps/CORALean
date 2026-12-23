module

public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.HPolytope.Float.HPolytope
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `PolyZonotope.isIntersectingHPolytope`, whether a polynomial zonotope can meet a polytope

CORA's `isIntersecting_(pZ, P, 'approx')`: the box of the image of the enclosing zonotope under the
rows of `P` reaches every inequality and every equality, these up to `tol`. A `false` proves the
sets apart, a `true` nothing.

## Inputs
* `pZ` – the polynomial zonotope
* `P` – the polytope, its rows as stored
* `tol` – tolerance of the equalities

## Output
* false when a row proves that no point of `pZ` meets it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The range of the rows `A` over a zonotope: the box of its image. -/
@[step_of PolyZonotope.isIntersectingHPolytope]
def PolyZonotope.step_rowBox {m : ℕ} (A : Fin m → Vec 𝕋 n) (Z : Zonotope (Vec 𝕋 n)) :
    Interval (Vec 𝕋 m) :=
  Zonotope.interval (Zonotope.mtimes A Z)


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.isIntersectingHPolytope (pZ : PolyZonotope (Vec 𝕋 n)) (P : HPolytope 𝕋 (Vec 𝕋 n))
    (tol : 𝕋) : Bool :=
  -- 1. the ranges of the rows over the enclosing zonotope
  let Z := pZ.zonotopeFold
  let B := PolyZonotope.step_rowBox P.A Z
  let Be := PolyZonotope.step_rowBox P.Ae Z
  -- 2. an inequality or an equality that no point meets
  let below := (List.finRange P.m).any fun i => ltStrict (P.b i) (B.inf i)
  let outside := (List.finRange P.me).any fun i =>
    ltStrict (P.be i) (subDown (Be.inf i) tol) || ltStrict (addUp (Be.sup i) tol) (P.be i)
  !(below || outside)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
