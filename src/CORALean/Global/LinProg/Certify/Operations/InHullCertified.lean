module

public import CORALean.Global.LinProg.HalfspacePrograms
public import CORALean.Global.LinProg.Certify.Operations.HullWeights

@[expose] public section

/-!
# Membership in a convex hull, proved by exact weights

CORA.cpp's `priv_in_hull` while its programs are checked: the solver of the hull program only
proposes which points carry a weight (those above `0`, then those above its feasibility tolerance
`1e-8`), and the weights are solved exactly on them (`hullWeights`). `true` is a proof, `false`
refutes nothing.

## Inputs
* `points` – the points, one row each
* `x` – the point

## Output
* whether `x` is proved in the hull of the points, or the error the solver raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =====================================  MAIN DEFINITION  ====================================== --

def inHullCertified (points : Array (Array 𝕋)) (x : Array 𝕋) : Except String Bool := do
  -- 1. no point has no hull
  if points.isEmpty then return false
  -- 2. the solver's weights
  let lp := hullProgramFloat points x
  let rs ← linprogFloat lp [lp.f]
  -- 3. exact weights on the points above the noise, first without one
  pure (rs.any fun r => r.status == .optimal &&
    [zero, ratUp ((1 : ℚ) / 10 ^ 8)].any fun noise => (hullWeights points x
      ((List.range r.x.size).filter fun k =>
        (ToRat.toRat (noise : 𝕋) < ToRat.toRat (r.x.getD k zero) : Bool))).isSome)

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
