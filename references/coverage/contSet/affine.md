# contSet/@affine

CORA methods of `contSet/@affine/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `Taylm` at order one (`Interval.taylm` at `N = 1`): CORA's `affine` is a subclass of `taylm`, built with `max_order = 1` (R-AFF).

| Method | State | In CORALean | Note |
|---|---|---|---|
| `affine` | float | [`Interval.taylm`](../../../src/CORALean/ContSet/Conversion/Real/Operations/Basic.lean), [`Interval.taylm_exact`](../../../src/CORALean/ContSet/Conversion/Real/Theorems/IntervalTaylmExact.lean), [`Interval.taylm_contains`](../../../src/CORALean/ContSet/Conversion/Real/Theorems/IntervalTaylmContains.lean) · float: [`Interval.taylm`](../../../src/CORALean/ContSet/Conversion/Float/Operations/Basic.lean), [`Interval.taylm_contains`](../../../src/CORALean/ContSet/Conversion/Float/Theorems/IntervalTaylmContains.lean), [`Taylm.affine`](../../../src/CORALean/ContSet/Taylm/Float/Operations/Affine.lean) | R-AFF: CORA's `affine` is a Taylor model of order one (`classdef affine < taylm`, built as `taylm(int, 1, ...)`), so the constructor is `Interval.taylm` at `N = 1`: one model `mid + rad · tᵢ` per coordinate, no remainder; exact at ℝ for a nonempty box. float: outer only (the float models' range contains the box); variable names are positional indices, and CORA's `opt_method`, `eps` and `tolerance` are not modelled; CORA.cpp's `Taylm::affine` (`from_interval` at order 1, zero terms left out, the radius the larger distance of the ends from the rounded center): `Taylm.affine`, proved to hold the box ([`Taylm.affine_contains`](../../../src/CORALean/ContSet/Taylm/Float/Theorems/AffineContains.lean)) |
