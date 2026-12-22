module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# The geometry of a two-dimensional convolution

ONNX's `Conv` (and CORA.cpp's `Conv2dOptions`): a `C x H x Wd` input, `outC` output channels, a
`kh x kw` kernel, the strides, dilations, zero padding and channel groups, and the condition under
which the convolution is defined. Its sizes are in `Operations/Basic.lean`, the maps it denotes in
`Definitions/Conv2d.lean`.

## Inputs
* `g` – geometry of the convolution

## Output
* whether the geometry is valid
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The geometry of a two-dimensional convolution. -/
structure Conv2dGeometry where
  /-- Input channels, height and width. -/
  C : ℕ
  H : ℕ
  Wd : ℕ
  /-- Output channels. -/
  outC : ℕ
  /-- Kernel height and width. -/
  kh : ℕ
  kw : ℕ
  /-- Strides. -/
  sh : ℕ
  sw : ℕ
  /-- Dilations. -/
  dh : ℕ
  dw : ℕ
  /-- Zero padding at the top, left, bottom and right. -/
  pt : ℕ
  pl : ℕ
  pb : ℕ
  pr : ℕ
  /-- Channel groups. -/
  groups : ℕ

/-- The geometry is one the convolution is defined at: positive kernel, strides and dilations,
groups dividing both channel counts, and a kernel no larger than the padded input. -/
structure Conv2dGeometry.IsValid (g : Conv2dGeometry) : Prop where
  kh_pos : 0 < g.kh
  kw_pos : 0 < g.kw
  sh_pos : 0 < g.sh
  sw_pos : 0 < g.sw
  dh_pos : 0 < g.dh
  dw_pos : 0 < g.dw
  groups_pos : 0 < g.groups
  C_dvd : g.C % g.groups = 0
  outC_dvd : g.outC % g.groups = 0
  fit_h : g.dh * (g.kh - 1) + 1 ≤ g.H + g.pt + g.pb
  fit_w : g.dw * (g.kw - 1) + 1 ≤ g.Wd + g.pl + g.pr

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
