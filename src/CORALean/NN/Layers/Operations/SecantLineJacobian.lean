module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Layers.Definitions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Data.Sign.Basic

@[expose] public section

/-!
# The derivatives of the sigmoid's line at its secant

The line of the sigmoid with the secant's slope `m`, clamped into the derivative's bracket, the
middle of the largest and the least `g(x) = σ(x) - m x` over `[l, u]` as offset and half their
distance as error, plus the rounding's share `w (1 + m max(|l|, |u|))`. The largest value is at `l`
or at the stationary point `X = 2 artanh √(1 - 4 m)` clipped into `[l, u]`, the least at `u` or at
`-X` clipped. At such a point `x` the value moves by `-x` times the slope's derivative, and with an
end that it is. CORA.cpp's `aux_sigmoid_jacobian`.

## Inputs
* `w` – the rounding's share
* `l` – the lower bound
* `u` – the upper bound

## Output
* the derivatives of the line in the bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

open Classical in
noncomputable def secantLineJacobian (w l u : ℝ) : LineJacobian ℝ :=
  let σ := Real.sigmoid
  let dl := σ l * (1 - σ l)
  let du := σ u * (1 - σ u)
  -- 1. the slope, the secant's clamped into the derivative's bracket, and its derivatives
  let low := σ l * (1 - σ u)
  let high := σ u * (1 - σ l)
  let secant := (σ u - σ l) / (u - l)
  let m := max low (min high secant)
  let ml := if high < secant ∧ low < high then -(σ u * dl) else
    if low ≤ secant then (m - dl) / (u - l) else (1 - σ u) * dl
  let mu := if high < secant ∧ low < high then (1 - σ l) * du else
    if low ≤ secant then (du - m) / (u - l) else -(σ l * du)
  -- 2. where `g` is largest and where it is least
  let g := fun x => σ x - m * x
  let X := 2 * Real.artanh (√(1 - 4 * m))
  let xt := min (max X l) u
  let xb := min (max (-X) l) u
  let top := if g l < g xt then xt else l
  let bot := if g xb < g u then xb else u
  -- 3. the derivatives of `g` there
  let inL := fun x => (if x = l then dl - m else 0) - x * ml
  let inU := fun x => (if x = u then du - m else 0) - x * mu
  -- 4. the rounding's share
  let reach := max |l| |u|
  let shareL := ml * reach + if |u| ≤ |l| then m * SignType.sign l else 0
  let shareU := mu * reach + if |u| ≤ |l| then 0 else m * SignType.sign u
  { slopeL := ml, slopeU := mu
    offsetL := (inL top + inL bot) / 2, offsetU := (inU top + inU bot) / 2
    errorL := (inL top - inL bot) / 2 + shareL * w
    errorU := (inU top - inU bot) / 2 + shareU * w }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
