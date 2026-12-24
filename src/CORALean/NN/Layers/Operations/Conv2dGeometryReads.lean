module

public import CORALean.NN.Layers.Operations.Conv2dGeometryTap

@[expose] public section

/-!
# The input pixels that output pixels of a convolution read

CORA.cpp's `Layer::conv_reads`: the receptive field of the output pixels, without the padding. A
pixel is the row-major index of a row and a column, in every channel the same.

## Inputs
* `g` – geometry of the convolution
* `out` – output pixels, `none` for an empty slot

## Output
* the input pixels
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The input pixels under the kernel at the output pixels `out`, sorted, each once. -/
def Conv2dGeometry.reads (g : Conv2dGeometry) (out : List (Option ℕ)) : List ℕ :=
  -- a pixel is an entry of the first channel, whose taps are the first `kh kw`
  let read := (out.filterMap id).flatMap fun o => (List.range (g.kh * g.kw)).filterMap (g.tap o)
  (List.range (g.H * g.Wd)).filter (read.contains ·)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
