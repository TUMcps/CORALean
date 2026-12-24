module

public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono
public import CORALean.ContSet.ConZonotope.Float.ConZonotope
public import CORALean.ContSet.PolyZonotope.Real.Operations.IdentE
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# CORA's `conPolyZono(cZ)` of a constrained zonotope with equality rows

`conPolyZono(c, G, eye(p), A, b, eye(p))`: the coefficients are the factors, one each, and every
equality row is a constraint row with its slack. Nothing is computed, so nothing rounds. CORA's
constrained zonotope has equality rows only; the inequality rows of `cZ.P` are not read
(`ConZonotope.conPolyZono` is the form that keeps them).

## Inputs
* `cZ` – constrained zonotope

## Output
* constrained polynomial zonotope over the same coefficients
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `conPolyZono(cZ)`: identity exponents for the generators and the equality rows. -/
def ConZonotope.conPolyZonoEq (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : ConPolyZono 𝕋 (Vec 𝕋 n) where
  p := cZ.h
  h := cZ.h
  qI := 0
  c := cZ.c
  G := cZ.G
  E := Real.PolyZonotope.identE cZ.h
  GI := Fin.elim0
  cons := ⟨cZ.P.me, cZ.h, cZ.P.Ae, Real.PolyZonotope.identE cZ.h, cZ.P.be, cZ.P.be_error,
    fun _ => .eq, Interval.unit cZ.h⟩
  cons_eq _ := rfl
  cons_dom := rfl
  I_error := cZ.I_error

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
