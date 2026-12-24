module

public import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotDual

@[expose] public section

/-!
# Every dual vector bounds the support function

No point of the set has a larger value along `a` than `ConZonotope.boundDotDual`, whatever the
weights are.

## Inputs
* `cZ` – constrained zonotope
* `c` – the functional
* `a` – direction
* `μ` – weights of the inequality rows
* `l` – weights of the equality rows

## Hypotheses
* `hc` – `a` reads as `c`

## Conclusion
* value below the bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.boundDotDual_le (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) {c : Vec ℝ n →ₗ[ℝ] ℝ}
    (a : Vec 𝕋 n) (hc : ∀ x : Vec ℝ n, c x = ∑ j, toReal (a j) * x j)
    (μ : Vec 𝕋 cZ.P.m) (l : Vec 𝕋 cZ.P.me) :
    ∀ x ∈ cZ.toSet, c x ≤ toReal (cZ.boundDotDual a hc μ l).val :=
  (cZ.boundDotDual a hc μ l).le

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
