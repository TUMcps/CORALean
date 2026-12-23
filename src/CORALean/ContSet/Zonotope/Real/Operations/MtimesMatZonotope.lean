module

public import CORALean.ContSet.Zonotope.Real.Zonotope
public import CORALean.Global.Tensor
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# `Zonotope.mtimesMatZonotope`

CORA's `matZonotope * zonotope`: a matrix zonotope acting on a vector zonotope, as `bilin` with
the generators in another order. The images `C gⱼ` of the generators of `Z` come first, so a
`linComb` of `Z` with the product pairs every generator with its own image. `Zonotope (Mat ℝ m n)`
is CORA's `matZonotope`. The construction is [1, Eq. (10)]: CORA cites a book here and no paper
behind it could be confirmed.

## Inputs
* `M` – matrix zonotope
* `Z` – zonotope

## Output
* zonotope enclosing the products

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Opus 5
-- Written:       06-September-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The center `C c`, then the generators `C gⱼ`, `Gₗ c` and `Gₗ gⱼ`. -/
noncomputable def Zonotope.mtimesMatZonotope (M : Zonotope (Mat ℝ m n)) (Z : Zonotope (Vec ℝ n)) :
    Zonotope (Vec ℝ m) where
  h := Z.h + M.h + M.h * Z.h
  c := M.c *ᵥ Z.c
  G := Fin.append (Fin.append (fun j => M.c *ᵥ Z.G j) (fun l => M.G l *ᵥ Z.c))
    (fun k => M.G (finProdFinEquiv.symm k).1 *ᵥ Z.G (finProdFinEquiv.symm k).2)

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
