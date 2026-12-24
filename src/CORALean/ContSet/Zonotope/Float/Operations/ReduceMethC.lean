module

public import CORALean.ContSet.Interval.Float.Operations.StoreMat
public import CORALean.ContSet.Zonotope.Float.Operations.MethCBasis
public import CORALean.ContSet.Zonotope.Float.Operations.BasisInverse
public import CORALean.ContSet.Zonotope.Float.Operations.BoxInBasis
public import CORALean.ContSet.Zonotope.Float.Operations.InverseResidual
public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `Zonotope.reduceMethC`

CORA's `reduce(Z, 'methC', o)` [1] in its enclosing form: a parallelotope `c + P [-ρ, ρ]ⁿ` along a
basis `P` of `n` of the generators. Where the exact layer inverts `P` and boxes `P⁻¹ Z` per
coordinate, a float layer can only check an inverse: `H` is a candidate (`basisInverse`) and
`inverseResidual ≤ 1/2` says it is good enough, whereupon the coordinates of the generators in the
basis are at most twice the largest `coordReach` in magnitude, one bound for all of them. If the
check fails, or there is no room to reduce, the set is returned unchanged. The product `ρ P` is
`boxInBasis`.

## Inputs
* `Z` – zonotope
* `o` – target order

## Output
* parallelotope enclosing the zonotope along a generator basis

## References

* [1] `contSet/@zonotope/private/priv_reduceMethC.m`, CORA (Sep. 2025). No
      paper behind the rule was confirmed.
-/

-- Authors:       Claude Opus 5.5
-- Written:       04-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.reduceMethC (Z : Zonotope (Vec 𝕋 n)) (o : ℕ) : Zonotope (Vec 𝕋 n) :=
  if o * n < Z.h then
    -- a basis of generators, and a candidate inverse of it
    let P := (Interval.storeMat Z.methCBasis).inf
    let H := (Interval.storeMat (Zonotope.basisInverse P)).inf
    if le (maximumOver (Zonotope.inverseResidual H P)) (half one) = true then
      let B := maximumOver (Zonotope.coordReach H fun i j => Z.G j i)
      let ρ := addUp B B
      Z.boxInBasis P fun _ => ρ
    else Z
  else Z

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
