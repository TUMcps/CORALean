module

public import CORALean.ContSet.Taylm.Float.Taylm

@[expose] public section

/-!
# `Taylm.affine`

Affine arithmetic as CORA.cpp's `Taylm::affine` builds it: `from_interval` at the order `1`, one
model per coordinate `i` of a bounded box, `mid + rad aᵢ` with `mid = (lo + hi) / 2` and
`rad = (hi - lo) / 2` in the variables `a₁, …, aₙ`, a term left out where its coefficient is `0`
(CORA.cpp's map stores only nonzero ones), and a zero remainder. The rounding of `mid` and `rad`
is not booked, so it is CORA.cpp's model and not an enclosure at a guaranteed format.

## Inputs
* `I` – bounded box

## Output
* one Taylor model of order `1` per coordinate
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.affine (I : Interval (Vec 𝕋 n)) : Fin n → Taylm 𝕋 n := fun i =>
  -- 1. the center and the radius of the coordinate
  let mid := half (addUp (I.inf i) (I.sup i))
  let rad := half (subUp (I.sup i) (I.inf i))
  -- 2. their terms, each unless it is zero
  let isZero := fun x : 𝕋 => le x zero && le zero x
  let terms := (if isZero mid then [] else [(mid, 0)]) ++
    (if isZero rad then [] else [(rad, Pi.single i 1)])
  ⟨terms, ⟨zero, zero⟩, ⟨zero, zero⟩, 1⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
