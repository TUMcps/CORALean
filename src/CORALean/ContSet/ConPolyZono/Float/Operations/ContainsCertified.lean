module

public import CORALean.ContSet.PolyZonotope.Float.Operations.ZeroCertified
public import CORALean.ContSet.ConPolyZono.Float.ConPolyZono

@[expose] public section

/-!
# Whether factors prove a point of a constrained polynomial zonotope

CORA.cpp's `contains` while its programs are checked: the point `y` is in the set if and only if
the polynomials `c + ∑ Gₗ α^Eₗ + ∑ GIⱼ βⱼ - y` and `A α^EC - b` have a common zero in the unit box
of the factors `(α, β)`. The solver's candidates are only hints (`zeroCertified`).

## Inputs
* `cPZ` – constrained polynomial zonotope
* `y` – point
* `hints` – candidates, each with its free factors and an approximate inverse

## Output
* true when the point is proved to be in the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The polynomials over the factors `(α, β)`: a row per coordinate, then one per constraint.
Not the constraint's work (certificate): the rows of both parts share the factors. -/
@[step_of ConPolyZono.containsCertified]
def ConPolyZono.step_rows (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (y : Vec 𝕋 n) :
    Fin (n + cPZ.cons.m) → List ((Fin (cPZ.p + cPZ.qI) → ℕ) × ℚ) :=
  Fin.addCases
    (fun i => (0, ToRat.toRat (cPZ.c i) - ToRat.toRat (y i)) ::
      ((List.ofFn fun l => (Fin.addCases (fun k => cPZ.E k l) fun _ => 0,
          ToRat.toRat (cPZ.G l i))) ++
        List.ofFn fun j => (Fin.addCases (fun _ => 0) fun k => if k = j then 1 else 0,
          ToRat.toRat (cPZ.GI j i))))
    -- the constraints
    fun r => (0, -ToRat.toRat (cPZ.cons.b r)) ::
      List.ofFn fun l => (Fin.addCases (fun k => cPZ.cons.R k l) fun _ => 0,
        ToRat.toRat (cPZ.cons.A r l))


-- =====================================  MAIN DEFINITION  ====================================== --

def ConPolyZono.containsCertified (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)) (y : Vec 𝕋 n)
    (hints : List (Array ℚ × Array ℕ × Array (Array ℚ))) : Bool :=
  hints.any fun h => zeroCertified (step_rows cPZ y) h.1 h.2.1 h.2.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
