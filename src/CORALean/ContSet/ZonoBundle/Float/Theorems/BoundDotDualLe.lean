module

public import CORALean.ContSet.ZonoBundle.Float.Operations.BoundDotDual

@[expose] public section

/-!
# Every dual vector bounds the support function of a bundle

No point of the bundle has a larger value along `a` than `ZonoBundle.boundDotDual`.

## Inputs
* `zB` – zonotope bundle
* `c` – the functional
* `a` – direction
* `l` – weights of the rows

## Hypotheses
* `hk` – the bundle has a member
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

theorem ZonoBundle.boundDotDual_le (zB : ZonoBundle (Vec 𝕋 n)) (hk : 0 < zB.k) {c : Vec ℝ n →ₗ[ℝ] ℝ}
    (a : Vec 𝕋 n) (hc : ∀ x : Vec ℝ n, c x = ∑ j, toReal (a j) * x j)
    (l : Vec 𝕋 (zB.conZonotopeAll hk).P.me) :
    ∀ x ∈ zB.toSet, c x ≤ toReal (zB.boundDotDual hk a hc l).val :=
  (zB.boundDotDual hk a hc l).le

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
