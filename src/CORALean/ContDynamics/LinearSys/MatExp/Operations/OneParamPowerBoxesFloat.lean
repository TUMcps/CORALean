module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowersFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.OfOneParamPoly

@[expose] public section

/-!
# The boxes of the powers of a matrix zonotope with one generator

`Aⁱ` for a member `A = C + β G` is a polynomial in the one parameter `β`, whose coefficients
`MatExp.oneParamPowers` holds [1, Thm. 1]; its box is that of `Zonotope.ofOneParamPoly`, where an
even power of `β` ranges over `[0, 1]` only. The power `Zonotope.matPow` takes the factors of a
product as independent and has `2ⁱ - 1` generators.

## Inputs
* `M` – matrix zonotope, one generator
* `η` – highest power

## Output
* interval matrices of the powers `0` to `η`, none for another number of generators

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes of `(C + β G)ⁱ` over `β ∈ [-1, 1]`, the error box of `M` in `C`. -/
def MatExp.oneParamPowerBoxes (M : Zonotope (Mat 𝕋 n n)) (η : ℕ) : List (Interval (Mat 𝕋 n n)) :=
  if h : M.h = 1 then
    let C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
    let G := Interval.point (M.G ⟨0, by omega⟩)
    let O : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero
    let Ps := MatExp.oneParamPowers C G η                                    -- (C + β G)ⁱ
    (List.range (η + 1)).map fun i =>
      (Zonotope.ofOneParamPoly (fun l => (Ps.getD i []).getD l O) i O).matInterval.materialiseMat
  else []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
