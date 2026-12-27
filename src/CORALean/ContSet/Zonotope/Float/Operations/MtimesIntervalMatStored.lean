module

public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBounds

@[expose] public section

/-!
# `Zonotope.mtimesIntervalMatStored`

An interval matrix times a zonotope with the generators of the zonotope only: the lower ends of
`M c` and of every `M g` are stored, and what the ends leave open goes into the box `I_error`.
`Zonotope.mtimesIntervalMat` takes the midpoint and one more generator per row. This form keeps the
number of generators, and so the order, of a matrix that is uncertain by rounding only.

## Inputs
* `IM` – interval matrix
* `Z` – zonotope

## Output
* zonotope enclosing the product, with as many generators as `Z`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The center `M c` and the generators `M g`, the ends' gaps and `M` times the error box. -/
def Zonotope.mtimesIntervalMatStored (IM : Interval (Mat 𝕋 m n)) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 m) :=
  let c := Interval.mtimesIntervalMat IM (Interval.point Z.c)
  let G := fun l => Interval.mtimesIntervalMat IM (Interval.point (Z.G l))
  Zonotope.ofEntryBounds c.inf c.sup (fun i l => (G l).inf i) (fun i l => (G l).sup i)
    (Interval.mtimesIntervalMat IM Z.I_error)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
