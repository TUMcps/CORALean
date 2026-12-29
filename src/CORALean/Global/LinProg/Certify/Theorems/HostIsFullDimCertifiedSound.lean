module

public import CORALean.Global.LinProg.Certify.Operations.HostIsFullDimCertified
public import CORALean.Global.LinProg.Certify.Theorems.InteriorCertifiedSound

@[expose] public section

/-!
# A constrained zonotope that CORA.cpp finds full-dimensional is

Whatever the solver returned. At `S = Z.exact` it is the exact set of the stored values.

## Inputs
* `tol` – the thickness that is refused
* `S` – the set as rational data
* `Z` – the set as the solver sees it

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* `S` has an interior point
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem HostConZonotope.isFullDimCertified_sound {tol : 𝕋} {S : ExactConZonotope}
    {Z : HostConZonotope 𝕋} (h : isFullDimCertified tol S Z = true) :
    (interior S.toSet).Nonempty := by
  obtain ⟨x, -, hx⟩ := (Option.any_eq_true _ _).mp h
  exact ExactConZonotope.interiorCertified_sound hx

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
