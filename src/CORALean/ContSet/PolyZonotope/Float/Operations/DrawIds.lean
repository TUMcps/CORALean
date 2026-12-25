module

public import Mathlib.Data.List.Range

@[expose] public section

/-!
# The identifiers that CORA.cpp's draws return

CORA.cpp's `priv_draw_ids` and `priv_reserve_ids`: a counter, from which a draw takes the next
block of identifiers, and which a reservation raises to the largest identifier of a new set. The
requests of a process are served one after the other (CORA.cpp's counter is atomic).

## Inputs
* `top` – the counter, the largest identifier drawn or reserved so far
* `requests` – `inl n` draws `n` identifiers, `inr ids` reserves `ids`

## Output
* per request the identifiers drawn, none for a reservation
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The identifiers drawn by each of the requests, from the counter `top` on. -/
def PolyZonotope.drawIds (top : ℤ) (requests : List (ℕ ⊕ List ℤ)) : List (List ℤ) :=
  match requests with
  | [] => []
  | .inl n :: rest =>
    (List.range n).map (fun i : ℕ => top + 1 + i) :: PolyZonotope.drawIds (top + n) rest
  | .inr ids :: rest => [] :: PolyZonotope.drawIds (ids.foldl max top) rest

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
