module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `expmNormInf`, as CORA.cpp computes it

The closed-form bound of `‖e^{Mt} - e^{Ct}‖_∞` over the matrices `M` of an interval matrix with
center `C` and radius `S`: `rS t / (1 - rAS t / 2)` plus
`(rA rS t² / 2) / (rA rAS t² / 4 - (rA + rAS) t / 2 + 1)`, where `rA`, `rS` and `rAS` are the
infinity norms of `C`, `S` and `|C| + S`.

## Inputs
* `inf` – lower bound of the interval matrix
* `sup` – upper bound
* `t` – time

## Output
* the bound and `1 - rAS t / 2`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The bound, and `1 - rAS t / 2`, which has to be positive for it to be one. -/
def MatExp.expmNormInfBound (inf sup : Fin n → Fin n → 𝕋) (t : 𝕋) : 𝕋 × 𝕋 :=
  let two : 𝕋 := addUp one one
  let half : 𝕋 := divUp one two
  -- the center and the radius
  let C := fun i j => mulUp (addUp (inf i j) (sup i j)) half
  let S := fun i j => mulUp (subUp (sup i j) (inf i j)) half
  let rA := maximumOver fun i => sumUp fun j => absolute (C i j)
  let rS := maximumOver fun i => sumUp fun j => absolute (S i j)
  let rAS := maximumOver fun i => sumUp fun j => addUp (absolute (C i j)) (S i j)
  let numerator := divUp (mulUp (mulUp rA rS) (mulUp t t)) two
  let denominator := addUp (subUp (divUp (mulUp (mulUp rA rAS) (mulUp t t)) (mulUp two two))
    (divUp (mulUp (addUp rA rAS) t) two)) one
  let oneMinus := subUp one (divUp (mulUp rAS t) two)
  (addUp (divUp numerator denominator) (divUp (mulUp rS t) oneMinus), oneMinus)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
