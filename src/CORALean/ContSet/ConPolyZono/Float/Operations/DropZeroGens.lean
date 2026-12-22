module

public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `ConPolyZono.dropZeroGens` over a floating-point scalar

The dependent and independent generators that are not zero, in their order, the exponents of the
kept ones with them: CORA.cpp's constructor also drops a merged column that sums to zero.

## Inputs
* `cPZ` – constrained polynomial zonotope

## Output
* the set without its zero generators
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The columns of `G` that are not zero, in their order. -/
@[step_of ConPolyZono.dropZeroGens]
def ConPolyZono.step_nonzeroCols {h : ℕ} (G : Fin h → Vec 𝕋 n) : List (Fin h) :=
  (List.finRange h).filter fun l =>
    !(List.finRange n).all fun i => le (G l i) zero && le zero (G l i)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The set without its zero generators, the others in their order. -/
def ConPolyZono.dropZeroGens (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) : ConPolyZono 𝕋 (Vec 𝕋 n) :=
  let ls := ConPolyZono.step_nonzeroCols cPZ.G
  let ks := ConPolyZono.step_nonzeroCols cPZ.GI
  { cPZ with
    h := ls.length
    G := fun t => cPZ.G ls[t.val]
    E := fun k t => cPZ.E k ls[t.val]
    qI := ks.length
    GI := fun j => cPZ.GI ks[j.val] }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
