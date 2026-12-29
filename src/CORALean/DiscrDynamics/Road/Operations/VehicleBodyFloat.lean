module

public import CORALean.Global.Float.FloatOps
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The probability of the cells that a vehicle body occupies

CORA.cpp's `vehicle_body_distribution` on one-dimensional cells: the probability of every old cell
that has one, widened by half the body on each side, goes to the new cells by the length each of
them shares with the widened cell.

## Inputs
* `old` – dividers of the old cells
* `new` – dividers of the new cells
* `stretch` – length of the body
* `p` – probability of every old cell

## Output
* the probability of every new cell
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {K N : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Cell `j` sums `p i` times the share of the widened old cell `i` that lies in it. -/
def Road.vehicleBodyFloat (old : Fin (K + 1) → 𝕋) (new : Fin (N + 1) → 𝕋) (stretch : 𝕋)
    (p : Fin K → 𝕋) : Fin N → 𝕋 :=
  let half : 𝕋 := FloatOps.half one
  fun j => (List.finRange K).foldl (fun q i =>
    -- an old cell without probability adds nothing
    if le (p i) zero && le zero (p i) then q else
    -- the old cell widened by the body, and what it shares with the new cell
    let low := addUp (old i.castSucc) (neg (mulUp half stretch))
    let high := addUp (old i.succ) (mulUp half stretch)
    let part := addUp (minimum high (new j.succ)) (neg (maximum low (new j.castSucc)))
    let share := if le part zero then zero else divUp part (addUp high (neg low))
    addUp q (mulUp (p i) share)) zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
