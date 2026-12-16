module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# The reductions and sums of polynomial zonotopes of CORA.cpp's poly-adaptive algorithm

The data of CORA.cpp's `priv_poly_ops` (the operations of polynomial zonotopes that
`reach_adaptive` at `'poly'` calls, CORA's `priv_reduceAdaptive.m` and its neighbours): a
polynomial zonotope as CORA.cpp stores it (the center, one generator per row, the exponent column
of each dependent generator and the identifiers of the factors), a call of one operation and its
result.
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A polynomial zonotope as CORA.cpp stores it. -/
structure NonlinearSys.PolyRaw (𝕋 : Type) where
  /-- The center. -/
  c : Array 𝕋
  /-- The dependent generators, one per row. -/
  G : Array (Array 𝕋)
  /-- The independent generators, one per row. -/
  GI : Array (Array 𝕋)
  /-- The exponents of each dependent generator, one entry per factor. -/
  E : Array (Array ℕ)
  /-- The identifiers of the factors. -/
  id : Array ℕ

/-- A call of one of the operations of `priv_poly_ops`. -/
inductive NonlinearSys.PolyOpsCall (𝕋 : Type) where
  /-- `priv_reduce_adaptive_poly(Z, diagpercent)`. -/
  | reduceAdaptive (Z : NonlinearSys.PolyRaw 𝕋) (diagpercent : 𝕋)
  /-- `priv_reduce_only_dep(Z, order)`. -/
  | reduceOnlyDep (Z : NonlinearSys.PolyRaw 𝕋) (order : ℕ)
  /-- `priv_poly_plus(Z1, Z2)`. -/
  | plus (Z1 Z2 : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_poly_plus(Z, zonotope(c, G))`, `G` one generator per row. -/
  | plusZonotope (Z : NonlinearSys.PolyRaw 𝕋) (c : Array 𝕋) (G : Array (Array 𝕋))
  /-- `priv_poly_exact_plus(Z1, Z2)`. -/
  | exactPlus (Z1 Z2 : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_poly_lin_comb(Z1, Z2)`. -/
  | linComb (Z1 Z2 : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_poly_interval_map([lo, hi], Z)`, the bounds one row of the matrix per entry. -/
  | intervalMap (lo hi : Array (Array 𝕋)) (Z : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_restructure(Z)`. -/
  | restructure (Z : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_absorb_independent(Z, above)`. -/
  | absorbIndependent (Z : NonlinearSys.PolyRaw 𝕋) (above : ℕ)
  /-- `priv_poly_radius(Z)`. -/
  | radius (Z : NonlinearSys.PolyRaw 𝕋)
  /-- `priv_volume_ratio_exceeds(Z, ratio)`. -/
  | volumeRatioExceeds (Z : NonlinearSys.PolyRaw 𝕋) (ratio : 𝕋)

/-- The result of a call: a set, a vector or a truth value. -/
inductive NonlinearSys.PolyOpsResult (𝕋 : Type) where
  /-- A polynomial zonotope. -/
  | set (Z : NonlinearSys.PolyRaw 𝕋)
  /-- A vector. -/
  | vec (v : Array 𝕋)
  /-- A truth value. -/
  | bool (b : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
