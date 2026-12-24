module

public import CORALean.ContSet.PolyZonotope.Float.Operations.ErrorBound
public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The range of a polynomial zonotope as a layer reads it

CORA.cpp's `aux_bounds` of `evaluatePolyZonotope`: a generator whose exponents are all even has a
factor product in `[0, 1]`, so it moves the center by half of itself and reaches half its length;
the others reach their length. Each part is summed on its own: the center with the shift, the reach
of the dependent generators (the even ones' halved sum, then the others'), that of the independent
ones. `PolyZonotope.interval` frees every dependent generator instead.

## Inputs
* `pZ` – polynomial zonotope

## Output
* an interval enclosing the polynomial zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.range (pZ : PolyZonotope (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  let even (l : Fin pZ.h) : Bool := decide (∀ k, pZ.E k l % 2 = 0)
  -- the even generators' part of a row, and the other generators' part
  let onEven (g : Fin pZ.h → 𝕋) (l : Fin pZ.h) : 𝕋 := if even l then g l else zero
  let onOdd (g : Fin pZ.h → 𝕋) (l : Fin pZ.h) : 𝕋 := if even l then zero else g l
  -- the reach of the dependent generators, then of the independent ones
  let reach : Vec 𝕋 n := fun i => addUp (half (sumUp (onEven fun l => absolute (pZ.G l i))))
    (sumUp (onOdd fun l => absolute (pZ.G l i)))
  let reachGI : Vec 𝕋 n := radius fun i j => pZ.GI j i
  { inf := fun i => subDown (subDown (subDown
        (addDown (pZ.c i) (half (sumDown (onEven fun l => pZ.G l i)))) (reach i)) (reachGI i))
      (PolyZonotope.errorBound pZ.I_error i)
    sup := fun i => addUp (addUp (addUp
        (addUp (pZ.c i) (half (sumUp (onEven fun l => pZ.G l i)))) (reach i)) (reachGI i))
      (PolyZonotope.errorBound pZ.I_error i) }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
