module

public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection

@[expose] public section

/-!
# Whether an ellipsoid reaches an offset, exactly

`q + d` lies in the ellipsoid of the shape matrix `Q` and the center `q` iff `d dᵀ ⪯ Q`, a singular
`Q` included; tested over ℚ by symmetric elimination (`negativeDirection`).

## Inputs
* `Q` – the shape matrix
* `d` – the offset from the center

## Output
* whether `Q` is symmetric and `Q - d dᵀ` positive semi-definite
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.holdsOffset (Q : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) : Bool :=
  (∀ i j, Q i j = Q j i : Bool) && (negativeDirection fun i j => Q i j - d i * d j).isNone

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
