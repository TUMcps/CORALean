module

public import CORALean.ContSet.Fullspace.Real.Fullspace
public import CORALean.Global.Corners

@[expose] public section

/-!
# `Fullspace.vertexIsTop`

The corners of the whole space as data: entry `j` of corner `l` is `+Inf` where this is true, else
`-Inf`. It runs, where `Fullspace.vertices` over `EReal` does not.

## Inputs
* `n` – dimension
* `l` – corner
* `j` – coordinate

## Output
* whether the entry is `+Inf`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether entry `j` of corner `l` is `+Inf`. -/
def Fullspace.vertexIsTop (n : ℕ) (l : Fin (2 ^ n)) (j : Fin n) : Bool := signEquiv n l j

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
