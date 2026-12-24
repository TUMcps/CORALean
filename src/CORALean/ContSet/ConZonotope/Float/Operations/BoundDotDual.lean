module

public import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotWeights

@[expose] public section

/-!
# The support function at a given dual vector

Weak duality for `max a (c + G ξ)` over `A ξ = b`, `|ξ_j| ≤ 1`: `a c + l b + Σ_j |a g_j - l A_j|`
for every `l`, the weights of any solver, rounded or not. The sums are those of `boundDotWeights`
at the positive and the negative part of `l`: `a c + (μ b + (l⁺ b + (l⁻ (-b) + Σ_j |r_j|)))`, each
from the last term, with `r_j = a g_j + (-μ A_j + (-l⁺ A_j + l⁻ A_j))`. A negative weight of an
inequality row counts as `0`.

## Inputs
* `cZ` – constrained zonotope
* `c` – the functional
* `a` – direction
* `μ` – weights of the inequality rows
* `l` – weights of the equality rows

## Hypotheses
* `hc` – `a` reads as `c`

## Output
* certified upper bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The bound at the signed weights `l` of the equality rows and `μ` of the inequality rows. -/
def ConZonotope.boundDotDual (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) {c : Vec ℝ n →ₗ[ℝ] ℝ}
    (a : Vec 𝕋 n) (hc : ∀ x : Vec ℝ n, c x = ∑ j, toReal (a j) * x j)
    (μ : Vec 𝕋 cZ.P.m) (l : Vec 𝕋 cZ.P.me) : FloatBound 𝕋 cZ.toSet c :=
  cZ.boundDotWeights a hc μ l (-l)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
