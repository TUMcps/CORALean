module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_PolyZonotope
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_PolyZonotope
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Operations.LevelSetIntersectSound

@[expose] public section

/-!
# `Location.guardIntersectLevelSetFloat`

CORA's `guardIntersect_levelSet` ([1, Sec. 3.2]) as CORA.cpp runs it on zonotopes: the interval of
each set of a crossing is cut to the points that can solve `f = 0` (kept as it is where the
contraction finds none), the union of these intervals is taken as a polynomial zonotope, and that
is intersected with the level set.

## Inputs
* `p` – terms of the elementary functions
* `k` – square-root steps
* `steps` – bisection steps of the roots
* `f` – function of the guard `f = 0`
* `tol` – tolerance of a point on the level set
* `order` – order of the columns of the result
* `Z₀` – first set of the crossing
* `Zs` – other sets of the crossing

## Output
* none if certified empty, else a box or a polynomial zonotope

## References

* [1] [N. Kochdumper and M. Althoff. "Reachability Analysis for Hybrid Systems with Nonlinear
      Guard Sets". Proceedings of the International Conference on Hybrid Systems: Computation and
      Control, 2020.](../../../../references/2020/kochdumper-hscc-nonlinear-guards.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The interval of a set cut to the points that can solve `f = 0`, the interval itself where none
is found. -/
@[step_of Location.guardIntersectLevelSetFloat]
def Location.step_levelBox (p k steps : ℕ) (f : DynExpr 𝕋) (Z : Zonotope (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  let I := Z.interval.materialise
  (Float.LevelSet.tightenDomainFloat p k steps [f] I).getD I


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The part of the union of the sets `Z₀ :: Zs` on the level set `f = 0`. -/
def Location.guardIntersectLevelSetFloat (p k steps : ℕ) (f : DynExpr 𝕋) (tol : 𝕋)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (Z₀ : Zonotope (Vec 𝕋 n))
    (Zs : List (Zonotope (Vec 𝕋 n))) :
    Option (Interval (Vec 𝕋 n) ⊕ PolyZonotope (Vec 𝕋 n)) :=
  -- 1. the union of the cut intervals
  let B := (Interval.orList (Location.step_levelBox p k steps f Z₀)
    (Zs.map (Location.step_levelBox p k steps f))).materialise
  -- 2. its intersection with the level set
  Float.LevelSet.intersectSoundFloat p k steps f tol order B.zonotope.polyZonotope.materialise

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
