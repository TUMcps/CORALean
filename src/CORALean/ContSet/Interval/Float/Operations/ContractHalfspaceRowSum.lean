module

public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# `Interval.contractHalfspaceRowSum`

`Interval.contractHalfspace` with another order of the sum: the rest of the row is the whole row's
least value over the box less the least value of the coordinate's own term, one sum for all
coordinates instead of one per coordinate. `a_j x_j ≤ b - (∑_k min a_k x_k - min a_j x_j)`, divided
by `a_j`, bounds `x_j`, and the result is clamped to the old bounds. This is the order of CORA's
`aux_fourierMotzkinApproximation` and of CORA.cpp's `fourier_motzkin_order` `"cora"`, whose
operations it takes one by one at round-to-nearest. A lower bound above the old upper one becomes
the old upper one, as there.

## Inputs
* `I` – interval box
* `a` – normal vector of the halfspace
* `b` – offset of the halfspace

## Output
* box shrunk to the part inside the halfspace `a ⬝ x ≤ b`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.contractHalfspaceRowSum (I : Interval (Vec 𝕋 n)) (a : Vec 𝕋 n) (b : 𝕋) :
    Interval (Vec 𝕋 n) :=
  let total := sumDown fun k =>                                    -- ≤ ∑_k a_k x_k
    minimum (mulDown (a k) (I.inf k)) (mulDown (a k) (I.sup k))
  let own := fun j => minimum (mulUp (a j) (I.inf j)) (mulUp (a j) (I.sup j))
  let c := fun j => subUp b (subDown total (own j))                -- c_j ≥ a_j x_j
  { inf := fun j => if ltStrict (a j) zero                         -- a_j < 0: x_j ≥ c_j / a_j
      then minimum (maximum (neg (divUp (c j) (neg (a j)))) (I.inf j)) (I.sup j) else I.inf j
    sup := fun j => if ltStrict zero (a j)                         -- a_j > 0: x_j ≤ c_j / a_j
      then minimum (maximum (divUp (c j) (a j)) (I.inf j)) (I.sup j) else I.sup j }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
