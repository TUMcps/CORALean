module

public import CORALean.NN.Operations.ReluLineAtSlope
public import Mathlib.Data.Sign.Basic

@[expose] public section

/-!
# The derivatives back through the line of one neuron

The neuron `x = c + ∑ⱼ gⱼ βⱼ` leaves its line as `a x + h / 2 ± h / 2`, `h = max(-a l, u - a u)`
(`ReluLine.atSlope`): the slope moves the center, the generators' entries and `h`; the center and
the entries also move `h` through the bounds `l`, `u`, at its larger end. The left end counts as the
larger one where the two are equal, as in CORA.cpp's `priv_alpha_gradients`.

## Inputs
* `p` – whether the neuron is carried on
* `a` – its slope
* `c` – its center
* `q` – the number of generators
* `g` – its entries of the generators
* `d` – the derivative in the center after the line
* `D` – the derivatives in the entries after it
* `r` – the derivative in the error `h / 2`

## Output
* the derivatives in the center, in the entries and in the slope
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

open Classical in
noncomputable def ReluLine.backprop (p : Bool) (a c : ℝ) {q : ℕ} (g : Fin q → ℝ) (d : ℝ)
    (D : Fin q → ℝ) (r : ℝ) : ℝ × (Fin q → ℝ) × ℝ :=
  let L := ReluLine.atSlope p a c g
  -- 1. whether `-a l` is the larger end of `h`
  let left := L.u - a * L.u ≤ -(a * L.l)
  -- 2. the slope's: through the center and the generators, and through `h`
  let ga := if L.cross then d * c + ∑ j, D j * g j + (d + r) * (if left then -L.l else -L.u) / 2
    else 0
  -- 3. the bounds', which move `h` at its larger end
  let wl := if L.cross ∧ left then -a / 2 else 0
  let wu := if L.cross ∧ ¬left then (1 - a) / 2 else 0
  let gl := d * wl + r * wl
  let gu := d * wu + r * wu
  -- 4. before the line: `l = c - ∑ |g|`, `u = c + ∑ |g|`
  (d * L.slope + gl + gu, fun j => L.slope * D j + SignType.sign (g j) * (gu - gl), ga)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
