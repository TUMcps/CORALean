module

public import CORALean.ContDynamics.NonlinearSys.Operations.PrecompStatErrorAdaptiveFloat
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.Zonotope.Float.Theorems.CartProdExact
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceAdaptiveOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `precompStatErrorAdaptiveFloat` holds the start set with a zero input

A point `a` of the start set with a zero input is in `Zdelta`, the Cartesian product of the reduced
start set and the origin.

## Inputs
* `fm` – float Hessian model
* `xs` – linearization point
* `U` – input zonotope
* `redFactor` – reduction factor
* `p` – square root precision
* `Rdelta` – start set less the linearization point
* `a` – point of the start set

## Hypotheses
* `ha` – the point is in the start set

## Conclusion
* the point with a zero input is in `Zdelta`
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The point of the start set with a zero input is in `Zdelta`. -/
theorem NonlinearSys.FloatHessModel.precompStatErrorAdaptiveFloat_mem_Zdelta
    (fm : NonlinearSys.FloatHessModel 𝕋 n m) (xs : Vec 𝕋 n) (U : Zonotope (Vec 𝕋 m))
    (redFactor : 𝕋) (p : ℕ) (Rdelta : PolyZonotope (Vec 𝕋 n)) {a : Vec ℝ n}
    (ha : a ∈ Rdelta.toSet) : -- --- CONCL ---
    Fin.append a (0 : Vec ℝ m) ∈
      (fm.precompStatErrorAdaptiveFloat xs U redFactor p Rdelta).2.toSet := by -- --- PROOF ---
  unfold NonlinearSys.FloatHessModel.precompStatErrorAdaptiveFloat
  dsimp only
  rw [Zonotope.materialise_eq, Zonotope.cartProd_exact]
  refine ⟨(a, 0), ⟨?_, ?_⟩, rfl⟩
  · rw [Zonotope.materialise_eq]
    exact Zonotope.reduceAdaptive_outer _ _ _ (PolyZonotope.zonotopeFold_contains _ ha)
  · -- the origin holds zero
    rw [Zonotope.origin, Zonotope.toSet_point]
    refine Set.mem_singleton_iff.mpr (funext fun _ => ?_)
    exact toReal_zero.symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
