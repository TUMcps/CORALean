module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# A polynomial zonotope stacked with an image that keeps its generators

CORA's `aux_appendU2X` on polynomial zonotopes, CORA.cpp's `evaluate_with_input`: the center and the
generators of the image `Y` below those of `X`, the factors and exponents of `X`, and zeros in the
state rows of the independent generators that `Y` adds. `none` where the counts do not fit.
`appendImage_mem` holds it to the pairs `(x, f x)` when `Y` tracks `f` over `X`.

## Inputs
* `X` – polynomial zonotope
* `Y` – image, the generators of `X` in front

## Output
* polynomial zonotope of the stacked coordinates, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `[X.c; Y.c]` with the generators `[X.G; Y.G]` and `[X.GI 0; Y.GI]`, or `none` if the counts do
not fit. -/
def PolyZonotope.appendImage (X : PolyZonotope (Vec 𝕋 n)) (Y : PolyZonotope (Vec 𝕋 m)) :
    Option (PolyZonotope (Vec 𝕋 (n + m))) :=
  if h : X.h = Y.h ∧ X.q ≤ Y.q then
    some { p := X.p, h := X.h, q := Y.q, c := Fin.append X.c Y.c,
           G := fun l => Fin.append (X.G l) (Y.G (Fin.cast h.1 l)), E := X.E,
           GI := fun j => Fin.append
             (if hj : j.val < X.q then X.GI ⟨j.val, hj⟩ else fun _ => zero) (Y.GI j),
           I_error := Interval.append X.I_error Y.I_error }
  else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
