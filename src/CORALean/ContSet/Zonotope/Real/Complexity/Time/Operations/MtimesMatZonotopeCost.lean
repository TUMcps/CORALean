module

public import CORALean.ContSet.Zonotope.Real.Operations.MtimesMatZonotope
public import CORALean.ContSet.Zonotope.Real.Complexity.Time.Operations.BilinCost

@[expose] public section

/-!
# `Zonotope.mtimesMatZonotopeCost`

Asserted, not proved: `Operations/MtimesMatZonotope.lean` applies `Zonotope.bilin`'s
products at matrix-vector application, one `Cost.matVec m n` per application.

## Inputs
* `m` – matrix row count
* `n` – matrix column count
* `hM` – matrix zonotope generator count
* `h` – vector zonotope generator count

## Output
* cost of multiplying a matrix zonotope with a zonotope
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       10-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =====================================  MAIN DEFINITION  ====================================== --

/-- What `Zonotope.mtimesMatZonotope` costs at `M : Zonotope (Mat ℝ m n)` of `hM`
generators and `Z` of `h`. -/
def Zonotope.mtimesMatZonotopeCost (m n hM h : ℕ) : Cost :=
  Zonotope.bilinCost (Cost.matVec m n) hM h

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
