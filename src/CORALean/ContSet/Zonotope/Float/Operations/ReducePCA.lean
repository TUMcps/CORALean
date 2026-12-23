module

public import CORALean.ContSet.Zonotope.Float.Operations.BoxInBasis
public import CORALean.ContSet.Zonotope.Float.Operations.CompactZeros
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.InverseResidual
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Zonotope.reducePCA`

CORA's `reduce(Z, 'pca')` [1]: the box of the generators along the principal axes `U` of their
points. The axes are an input, as a float layer cannot compute them exactly: `Uᵀ` is their inverse
up to rounding, which `inverseResidual` measures. With `r` the reach of the generators along the
axes and `q` the residual, no coordinate exceeds `2 max r` where `q ≤ 1/2`, so the coordinate `k`
is at most `r k + q k · 2 max r`. Axes that fail the test leave the set unchanged, as does a set of
at most `n` nonzero generators. CORA keeps `r k` alone, which is not enough for rounded axes.

## Inputs
* `Z` – zonotope
* `U` – proposed axes, one per column

## Output
* zonotope with one generator per axis

## References

* [1] `contSet/@zonotope/private/priv_reducePCA.m`, CORA (Sep. 2025).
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

/-- The half-widths of the box along the axes. -/
@[step_of Zonotope.reducePCA]
def Zonotope.step_pcaWidth (Z : Zonotope (Vec 𝕋 n)) (U : Mat 𝕋 n n) : Vec 𝕋 n :=
  -- the reach along each axis, the largest of them twice
  let r : Vector 𝕋 n := Vector.ofFn (Zonotope.coordReach (fun i j => U j i) fun i j => Z.G j i)
  let B := maximumOver fun i : Fin n => r[i]
  let ρ : Vector 𝕋 n := Vector.ofFn fun k =>
    addUp r[k] (mulUp (Zonotope.inverseResidual (fun i j => U j i) U k) (addUp B B))
  fun k => ρ[k]


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.reducePCA (Z : Zonotope (Vec 𝕋 n)) (U : Mat 𝕋 n n) : Zonotope (Vec 𝕋 n) :=
  -- nothing to reduce, or axes that are not orthogonal enough
  if Z.compactZeros.h ≤ n then Z
  else if le (maximumOver (Zonotope.inverseResidual (fun i j => U j i) U)) (half one) = true then
    Z.boxInBasis U (Z.step_pcaWidth U)
  else Z

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
