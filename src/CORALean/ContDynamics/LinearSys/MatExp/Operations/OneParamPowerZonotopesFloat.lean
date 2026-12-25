module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowersFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.PowDownFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.PowUpFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBoundsMat
public import CORALean.ContSet.Interval.Float.Operations.MatPlus

@[expose] public section

/-!
# The powers of `r (C + β G)` as matrix zonotopes

The `k`-th power of a matrix zonotope with one generator is a polynomial in `β`. CORA.cpp keeps it
as a zonotope with the constant coefficient as center and one generator per power of `β`, then
scales by `r^k`; `MatExp.oneParamPowers` encloses the coefficients. More generators give `[]`.

## Inputs
* `M` – matrix zonotope with one generator
* `r` – step
* `η` – largest power

## Output
* the zonotopes of the powers `1, …, η`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The powers `1, …, η` of `r M`, one generator per power of the parameter. -/
def MatExp.oneParamPowerZonotopes (M : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (η : ℕ) :
    List (Zonotope (Mat 𝕋 n n)) :=
  if h : M.h = 1 then
    let C := (Interval.matPlus (Interval.point M.c) M.I_error).materialiseMat
    let G := Interval.point (M.G ⟨0, by omega⟩)
    let Ps := MatExp.oneParamPowers C G η                                    -- (C + β G)ᵏ
    let O : Interval (Mat 𝕋 n n) := Interval.point fun _ _ => zero
    List.ofFn fun i : Fin η =>
      let K := fun l => (Ps.getD (i.val + 1) []).getD l O                       -- coefficient of βˡ
      Zonotope.matSmul (MatExp.powDown (i.val + 1) r) (MatExp.powUp (i.val + 1) r)
        (Zonotope.ofEntryBoundsMat (K 0).inf (K 0).sup
          (fun j : Fin (i.val + 1) => (K (j.val + 1)).inf)
          (fun j => (K (j.val + 1)).sup) O)
  else []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
