module

public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopePolyZonotopeContains
public import CORALean.ContSet.Interval.Float.Theorems.OrListOuter
public import CORALean.HybridDynamics.Operations.LocationGuardLevelSetFloat
public import CORALean.HybridDynamics.Theorems.LevelSetIntersectSoundFloatOuter
public import CORALean.HybridDynamics.Theorems.LevelSetTightenDomainFloatOuter

@[expose] public section

/-!
# The level set guard step keeps every state on the guard

A state of one of the sets of a crossing at which the function of the guard is `0` lies in the
result of `Location.guardIntersectLevelSetFloat` ([1, Sec. 3.2]), which is then not the empty one.

## Inputs
* `p` – terms of the elementary functions
* `k` – square-root steps
* `steps` – bisection steps of the roots
* `f` – function of the guard `f = 0`
* `tol` – tolerance of a point on the level set
* `order` – order of the columns of the result
* `Z₀` – first set of the crossing
* `Zs` – other sets of the crossing
* `Z` – set of the crossing
* `x` – state

## Hypotheses
* `hZ` – `Z` is one of the sets
* `hx` – the state is in it
* `hf` – the state is on the guard

## Conclusion
* there is a result, and it holds the state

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem Location.guardIntersectLevelSetFloat_outer (p k steps : ℕ) (f : DynExpr 𝕋) (tol : 𝕋)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (Z₀ : Zonotope (Vec 𝕋 n))
    (Zs : List (Zonotope (Vec 𝕋 n))) {Z : Zonotope (Vec 𝕋 n)} {x : Vec ℝ n}
    (hZ : Z ∈ Z₀ :: Zs) (hx : x ∈ Z.toSet) (hf : f.eval x (Fin.elim0 : Vec ℝ 0) = 0)
    : -- --- CONCL ---
    ∃ R, Location.guardIntersectLevelSetFloat p k steps f tol order Z₀ Zs = some R
      ∧ x ∈ R.elim (fun B => B.toSet) fun P => P.toSet := by -- --- PROOF ---
  -- the cut interval of the set that holds the state holds it
  have hbox : x ∈ (Location.step_levelBox p k steps f Z).toSet := by
    have hI : x ∈ Z.interval.materialise.toSet := by
      rw [Interval.materialise_eq]
      exact Zonotope.interval_contains Z hx
    obtain ⟨r, hr, hxr⟩ := Float.LevelSet.tightenDomainFloat_outer p k steps [f]
      Z.interval.materialise hI (by simpa using hf)
    simp only [Location.step_levelBox, hr, Option.getD_some]
    exact hxr
  -- so does the union, and its polynomial zonotope
  have hB : x ∈ (Interval.orList (Location.step_levelBox p k steps f Z₀)
      (Zs.map (Location.step_levelBox p k steps f))).toSet :=
    Interval.mem_orList (I := Location.step_levelBox p k steps f Z)
      (by rw [← List.map_cons]; exact List.mem_map_of_mem hZ) hbox
  refine Float.LevelSet.intersectSoundFloat_outer p k steps f tol order _ ?_ hf
  rw [PolyZonotope.materialise_eq, Interval.materialise_eq]
  exact Zonotope.polyZonotope_contains _ (Interval.zonotope_contains _ hB)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
