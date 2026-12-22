module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The center and radii of a box

CORA.cpp's `(lo + hi) / 2` and `(hi - lo) / 2`, the radii widened by the center's rounding.

## Inputs
* `l` – the box's lower end
* `u` – its upper end

## Output
* the center and the radii
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box `[l, u]` as its center `(u + l)/2`, rounded up, and radii `(u - l)/2` widened by the
center's rounding, so that `[x - r, x + r]` holds `[l, u]` (none at round-to-nearest). -/
def SetBasedNet.centerBox (l u : Vector 𝕋 n) : Vector 𝕋 n × Vector 𝕋 n :=
  (Vector.ofFn fun j => half (addUp (u.get j) (l.get j)),
    Vector.ofFn fun j => half (addUp (subUp (u.get j) (l.get j))
      (subUp (addUp (u.get j) (l.get j)) (addDown (u.get j) (l.get j)))))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
