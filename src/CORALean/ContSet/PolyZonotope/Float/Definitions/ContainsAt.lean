module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A point of a polynomial zonotope at given factor values

`x` is the point of `pZ` at the values `a` of the dependent factors and `β` of the independent ones,
up to the error box. `fiber` hides `β`; a set built from `pZ` and from its image under a network
shares both.

## Inputs
* `pZ` – polynomial zonotope
* `a` – values of the dependent factors
* `β` – values of the independent factors
* `x` – point

## Output
* proposition that the point is the set's at these factor values
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.ContainsAt (pZ : PolyZonotope (Vec 𝕋 n)) (a : Fin pZ.p → ℝ) (β : Fin pZ.q → ℝ)
    (x : Vec ℝ n) : Prop :=
  (∀ j, |β j| ≤ 1) ∧ ∃ e ∈ pZ.I_error.toSet, ∀ i, x i = toReal (pZ.c i)
    + (∑ l, toReal (pZ.G l i) * Real.PolyZonotope.monomial pZ.E a l)
    + (∑ j, toReal (pZ.GI j i) * β j) + e i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
