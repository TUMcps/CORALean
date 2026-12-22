module

public import CORALean.ContSet.PolyZonotope.Float.Operations.CompactGens
public import CORALean.ContSet.PolyZonotope.Float.Operations.KeepTab
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.MergedColUp
public import CORALean.ContSet.PolyZonotope.Float.Operations.RepTab
public import CORALean.ContSet.PolyZonotope.Float.Operations.TabAt

@[expose] public section

/-!
# `compactGens`, computed once and stored

`compactGens` rescans the exponent matrix for each of the `n · h` entries and each of the `h`
summands under it. Here the matrix is scanned once, into a table of representatives and a table of
kept columns, every entry is read through those, and the result is stored; it is the same set
(`compactGensStored_eq`).

## Inputs
* `pZ` – polynomial zonotope

## Output
* polynomial zonotope with equal-exponent generators merged
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.compactGensStored (pZ : PolyZonotope (Vec 𝕋 n)) : PolyZonotope (Vec 𝕋 n) :=
  let rt := PolyZonotope.repTab pZ.E
  let kt := PolyZonotope.keepTab rt
  let r : Fin pZ.h → Fin pZ.h := fun l => rt.getD l.val l
  let k := PolyZonotope.tabAt (PolyZonotope.repKeep pZ.E) kt
  -- the merged generators, and what each can be off by, in the box
  { p := pZ.p
    h := (PolyZonotope.repKeep pZ.E).card
    q := pZ.q
    c := pZ.c
    G := fun j i => PolyZonotope.fiberDown r (fun i l => pZ.G l i) i (k j)
    E := fun a j => pZ.E a (k j)
    GI := pZ.GI
    I_error := pZ.I_error.plus (PolyZonotope.generatorError fun i j =>
      subUp (PolyZonotope.fiberUp r (fun i l => pZ.G l i) i (k j))
        (PolyZonotope.fiberDown r (fun i l => pZ.G l i) i (k j))) :
    PolyZonotope (Vec 𝕋 n) }.materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
