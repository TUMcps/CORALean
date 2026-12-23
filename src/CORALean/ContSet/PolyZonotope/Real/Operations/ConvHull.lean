module

public import CORALean.ContSet.PolyZonotope.Real.Operations.Combinations
public import CORALean.ContSet.PolyZonotope.Real.Operations.LinComb
public import CORALean.ContSet.PolyZonotope.Real.Operations.NoIndep
public import CORALean.ContSet.Zonotope.Real.Operations.LinComb

@[expose] public section

/-!
# `PolyZonotope.convHull`

CORA's `@polyZonotope/convHull_` for a second set that is a polynomial zonotope
(`aux_convHullMult`), with one change: CORA joins the dependent part of each set with itself once by
`linComb`, which is not enough in dimension three (`PolyZonotope.convHull_cora_counterexample`).
Here the combinations of `max n 2` points of each are taken (`PolyZonotope.combinations`), the same
set for `n ≤ 2`, and joined with each other, so the hull of the union is in the result
(`PolyZonotope.convexHull_union_subset_convHull`). The independent generators are those of
`enclose(Z1, Z2)` for the zero-centered zonotopes of the independent blocks (`Zonotope.linComb`).

## Inputs
* `pZ₁` – first polynomial zonotope
* `pZ₂` – second polynomial zonotope

## Output
* polynomial zonotope enclosing the convex hull of both
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       10-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def PolyZonotope.convHull (pZ₁ pZ₂ : PolyZonotope (Vec ℝ n)) :
    PolyZonotope (Vec ℝ n) :=
  -- pZ1_ = polyZonotope(pZ1.c, pZ1.G, [], pZ1.E, pZ1.id), and pZ2_ likewise
  let pZ₁' := pZ₁.noIndep
  let pZ₂' := pZ₂.noIndep
  -- the segments between the combinations of max n 2 points of each
  let pZ := (pZ₁'.combinations (max n 2)).linComb (pZ₂'.combinations (max n 2))
  -- Z1 = zonotope(c0, pZ1.GI), Z2 = zonotope(c0, S.GI)
  let Z₁ : Zonotope (Vec ℝ n) := ⟨pZ₁.q, 0, pZ₁.GI⟩
  let Z₂ : Zonotope (Vec ℝ n) := ⟨pZ₂.q, 0, pZ₂.GI⟩
  -- Z = enclose(Z1, Z2)
  let Z := Z₁.linComb Z₂
  -- pZ.GI = Z.G
  { pZ with q := Z.h, GI := Z.G }

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
