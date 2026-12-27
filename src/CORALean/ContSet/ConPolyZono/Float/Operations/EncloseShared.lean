module

public import CORALean.ContSet.ConPolyZono.Float.Operations.Basic
public import CORALean.ContSet.Conversion.Float.Operations.ConPolyZono_to_PolyZonotope
public import CORALean.ContSet.PolyLevelSet.Float.Operations.PadVars
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.EncloseShared

@[expose] public section

/-!
# `ConPolyZono.encloseShared`

CORA's `enclose(cPZ, cPZ2)` of two sets with the same identifiers, exponents and constraints: the
polynomial parts enclosed over the shared factors (`PolyZonotope.encloseShared`), which adds one
factor for the position between the sets, and the constraints as they are, which do not read the
new factor. The second set enters by its polynomial part, as its constraints are the first one's.

## Inputs
* `cPZ` – first constrained polynomial zonotope
* `pZ` – polynomial part of the second one
* `order` – order of equal exponent columns (CORA's hash order)

## Hypotheses
* `hh` – both have the same number of dependent generators

## Output
* constrained polynomial zonotope of the segments between the points of both at equal factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ConPolyZono.encloseShared (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (pZ : PolyZonotope (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) (hh : pZ.h = cPZ.h) : ConPolyZono 𝕋 (Vec 𝕋 n) :=
  let P := (cPZ.polyZonotope.encloseShared pZ hh).construct order
  { p := cPZ.p + 1
    h := P.h
    qI := P.q
    c := P.c
    G := P.G
    E := fun k => P.E (Fin.cast (PolyZonotope.construct_p _ order).symm k)
    GI := P.GI
    -- the constraints do not read the new factor
    cons := cPZ.cons.padVars (Interval.unit 1)
    cons_eq := cPZ.cons_eq
    cons_dom := Interval.append_eq_unit cPZ.cons_dom rfl
    I_error := P.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
