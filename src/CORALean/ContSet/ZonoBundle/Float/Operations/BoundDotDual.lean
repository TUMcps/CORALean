module

public import CORALean.ContSet.ConZonotope.Float.Operations.BoundDotDual
public import CORALean.ContSet.ConZonotope.Float.Operations.SupportBound
public import CORALean.ContSet.Conversion.Float.Operations.ZonoBundle_to_ConZonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_HPolytope
public import CORALean.ContSet.Conversion.Float.Theorems.ZonoBundleConZonotopeAllContains
public import CORALean.ContSet.ZonoBundle.Float.Operations.SupportBound

@[expose] public section

/-!
# The support function of a bundle at a given dual vector

The bound of `ConZonotope.boundDotDual` for the constrained zonotope of the whole bundle,
`ZonoBundle.conZonotopeAll`: one equality row per coordinate and further member, `G₁ ξ₁ - G_i ξ_i =
c_i - c₁`. No linear program is solved.

## Inputs
* `zB` – zonotope bundle
* `c` – the functional
* `a` – direction
* `l` – weights of the rows

## Hypotheses
* `hk` – the bundle has a member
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

/-- The bound of the bundle at the weights `l` of the rows of `conZonotopeAll`. -/
def ZonoBundle.boundDotDual (zB : ZonoBundle (Vec 𝕋 n)) (hk : 0 < zB.k) {c : Vec ℝ n →ₗ[ℝ] ℝ}
    (a : Vec 𝕋 n) (hc : ∀ x : Vec ℝ n, c x = ∑ j, toReal (a j) * x j)
    (l : Vec 𝕋 (zB.conZonotopeAll hk).P.me) : FloatBound 𝕋 zB.toSet c where
  val := ((zB.conZonotopeAll hk).boundDotDual a hc (fun _ => zero) l).val
  le _ hx := ((zB.conZonotopeAll hk).boundDotDual a hc (fun _ => zero) l).le _
    (zB.conZonotopeAll_contains hk hx)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
