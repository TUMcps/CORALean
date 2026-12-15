module

public import CORALean.ContSet.ConPolyZono.Float.Operations.ToPolyZonotope
public import CORALean.ContSet.PolyZonotope.Float.Theorems.QuadMapCoraP

@[expose] public section

/-!
# `ConPolyZono.quadMapCora` over a floating-point scalar

CORA's `@conPolyZono/quadMap` as CORA.cpp computes it: the polynomial part through
`PolyZonotope.quadMapCora` (the products of the columns of `[c G]`, the zonotope maps of the
independent part, CORA's constructor in the column order `order`, the constant into the center),
the constraints kept on the same factors. The factors are those of the set: the constructor and
the folding of the constants keep every factor (`quadMapCora_p`). The float `ConPolyZono.quadMap`
(`quadMap_outer`) is the sound definition; this one follows CORA.cpp's order so that the two agree
bit for bit at round-to-nearest, and no theorem about its set is stated.

## Inputs
* `Q` – quadratic form per output coordinate
* `order` – column order of CORA's constructor
* `cPZ` – constrained polynomial zonotope

## Output
* the polynomial part's `quadMapCora`, with the constraints of `cPZ`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `quad_map` of a constrained polynomial zonotope: `quadMapCora` of the polynomial
part, the constraints kept. -/
def ConPolyZono.quadMapCora (Q : Fin m → Mat 𝕋 n n) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) : ConPolyZono 𝕋 (Vec 𝕋 m) :=
  -- 1. the image of the polynomial part
  let S := cPZ.toPolyZonotope.quadMapCora Q order
  -- 2. its factors are those of the set
  let hp : S.p = cPZ.p := PolyZonotope.quadMapCora_p Q order cPZ.toPolyZonotope
  -- 3. the constraints on them, kept
  { p := cPZ.p, h := S.h, qI := S.q, c := S.c, G := S.G, E := fun k => S.E (Fin.cast hp.symm k),
    GI := S.GI, cons := cPZ.cons, cons_eq := cPZ.cons_eq, cons_dom := cPZ.cons_dom,
    I_error := S.I_error }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
