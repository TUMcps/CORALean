module

public import CORALean.NN.Layers.Operations.PolyErrorFit

@[expose] public section

/-!
# The polynomial of one region of the ReLU

The polynomial and error radius that `findRegionPolys` reports for a region `[l, u]`: from the
coefficients `pre` of a fit by `polyErrorFit`, which moves the constant and bounds the error;
without
a fit, on a region where the ReLU is linear, the ReLU itself with radius `0`.

## Inputs
* `cells` – cells of the error bound
* `pre` – coefficients of the fit, constant first; none for a linear region
* `l` – lower end
* `u` – upper end

## Output
* coefficients, constant first, and radius
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The region's polynomial and radius; `none` where neither applies. -/
def reluRegionFit (cells : ℕ) (pre : Option (Fin (n + 1) → 𝕋)) (l u : 𝕋) :
    Option ((m : ℕ) × (Fin (m + 1) → 𝕋) × 𝕋) :=
  match pre with
  | some c => (polyErrorFit .relu 26 cells c l u).map fun r => ⟨n, r.1, r.2⟩
  | none =>
    if le u zero then some ⟨1, fun _ => zero, zero⟩
    else if le zero l then some ⟨1, fun i => if i = 0 then zero else one, zero⟩
    else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
