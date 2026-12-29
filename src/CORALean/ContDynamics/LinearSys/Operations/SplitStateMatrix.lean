module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `LinearSys.splitStateMatrix`

The sampled terms of a linear system, as CORA.cpp reads them off the first rows of the exponential
of `[A M; 0 0] Δt`: the first `n` columns are the sampled `A`, the others the sampled terms of the
columns of `M` (`B`, `c`, `E`). Nothing is computed, so nothing rounds.

## Inputs
* `S` – the first `n` rows of the exponential

## Output
* the sampled system matrix and the sampled terms
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} {n q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The columns of `S` split after the first `n`. -/
def LinearSys.splitStateMatrix (S : Mat 𝕋 n (n + q)) : Mat 𝕋 n n × Mat 𝕋 n q :=
  (fun i j => S i (Fin.castAdd q j), fun i j => S i (Fin.natAdd n j))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
