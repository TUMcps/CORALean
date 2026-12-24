module

public import CORALean.ContSet.Taylm.Float.Taylm

@[expose] public section

/-!
# `Taylm.affine`

Affine arithmetic as CORA.cpp's `Taylm::affine` builds it: `from_interval` at the order `1`, one
model per coordinate `i` of a bounded box, `mid + rad aᵢ` with `mid = (lo + hi) / 2` and
`rad = max(hi - mid, mid - lo)` in the variables `a₁, …, aₙ`, a term left out where its
coefficient is `0` (CORA.cpp's map stores only nonzero ones), and a zero remainder. The radius
reaches both ends from the rounded center, so nothing is left to book (`Taylm.affine_contains`);
half the width would not (`fromInterval_radius_counterexample`).

## Inputs
* `I` – bounded box

## Output
* one Taylor model of order `1` per coordinate
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.affine (I : Interval (Vec 𝕋 n)) : Fin n → Taylm 𝕋 n := fun i =>
  -- 1. the center of the coordinate, and the larger distance of its ends
  let mid := half (addUp (I.inf i) (I.sup i))
  let rad := maximum (subUp (I.sup i) mid) (subUp mid (I.inf i))
  -- 2. their terms, each unless it is zero
  let isZero := fun x : 𝕋 => le x zero && le zero x
  let terms := (if isZero mid then [] else [(mid, 0)]) ++
    (if isZero rad then [] else [(rad, Pi.single i 1)])
  ⟨terms, ⟨zero, zero⟩, ⟨zero, zero⟩, 1⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
