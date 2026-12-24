module

public import CORALean.NN.Layers.Operations.Basic

@[expose] public section

/-!
# The input that a tap of a convolution reads

Output `j` is entry `(o, y, x)` of the output image, tap `l` entry `(ci, ky, kx)` of its channel's
kernel, both row-major; a tap on the padding reads nothing.

## Inputs
* `g` – geometry of the convolution
* `j` – index of the output
* `l` – index of the tap

## Output
* the input's index, `none` on the padding
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The input that tap `l` of output `j` reads, as a row-major index; none on the padding. -/
def Conv2dGeometry.tap (g : Conv2dGeometry) (j l : ℕ) : Option ℕ :=
  let (o, y, x) := (j / (g.Ho * g.Wo), j / g.Wo % g.Ho, j % g.Wo)
  let (ci, ky, kx) := (l / (g.kh * g.kw), l / g.kw % g.kh, l % g.kw)
  let (py, px) := (y * g.sh + ky * g.dh, x * g.sw + kx * g.dw)
  if g.pt ≤ py ∧ py < g.pt + g.H ∧ g.pl ≤ px ∧ px < g.pl + g.Wd then
    some (((o / (g.outC / g.groups) * g.cg + ci) * g.H + (py - g.pt)) * g.Wd + (px - g.pl))
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
