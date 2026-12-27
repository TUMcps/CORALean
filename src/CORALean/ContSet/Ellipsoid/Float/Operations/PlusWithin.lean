module

public import CORALean.ContSet.Ellipsoid.Float.Operations.BoxRadius
public import CORALean.ContSet.Ellipsoid.Float.Operations.CenterResidual
public import CORALean.ContSet.Ellipsoid.Float.Operations.Inflate
public import CORALean.ContSet.Ellipsoid.Float.Operations.IsPsd
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul

@[expose] public section

/-!
# `Ellipsoid.plusWithin`

The enclosure of the sum of two ellipsoids of shape `w₁ Q₁ + w₂ Q₂`, for weights known up to a
bracket each: the squared scalings of `Ellipsoid.plus`, or Halder's `1 + 1/β` and `1 + β`.

The shape is computed as an interval matrix and stored rounded upward (`inflate`), the center's
rounding paid into the box. An operand whose `Q` `isPsd` cannot certify enters through its box `q ±
√diag(Q)` (`boxRadius`), which holds its nominal part whatever `Q` is.

## Inputs
* `W₁` – bracket of the weight of `E₁`
* `W₂` – bracket of the weight of `E₂`
* `E₁` – first ellipsoid
* `E₂` – second ellipsoid

## Output
* ellipsoid enclosing the sum if the inverse weights sum to at most one
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.plusWithin (W₁ W₂ : Interval 𝕋) (E₁ E₂ : Ellipsoid 𝕋 n) : Ellipsoid 𝕋 n :=
  -- the operands whose shape is certified enter as `w Q`, the others as their box
  let c₁ : Bool := Ellipsoid.isPsd E₁.Q
  let c₂ : Bool := Ellipsoid.isPsd E₂.Q
  let X₁ : Interval (Mat 𝕋 n n) := if c₁ then
      Interval.smul W₁.inf W₁.sup (Interval.point E₁.Q)
    else Interval.point fun _ _ => zero
  let X₂ : Interval (Mat 𝕋 n n) := if c₂ then
      Interval.smul W₂.inf W₂.sup (Interval.point E₂.Q)
    else Interval.point fun _ _ => zero
  let B₁ : Interval (Vec 𝕋 n) := if c₁ then Interval.origin n
    else Interval.symmetric (Ellipsoid.boxRadius 64 E₁)
  let B₂ : Interval (Vec 𝕋 n) := if c₂ then Interval.origin n
    else Interval.symmetric (Ellipsoid.boxRadius 64 E₂)
  -- `w₁ Q₁ + w₂ Q₂`, entrywise between two roundings, stored rounded upward
  { Q := Ellipsoid.inflate (Interval.matPlus X₁ X₂)
    q := fun i => addDown (E₁.q i) (E₂.q i)
    I_error := (((E₁.I_error.plus E₂.I_error).plus (Ellipsoid.centerResidual E₁.q E₂.q)).plus
      B₁).plus B₂ }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
