module

public import CORALean.ContDynamics.NonlinearSys.Operations.AbstrErrAdaptiveFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.AbstrErrLinFloatMem
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceAdaptiveOuter

@[expose] public section

/-!
# `abstrErrAdaptiveFloat` holds the remainder over `Rmax`

At a state of `Rmax` and an input of `U`, `f` less its affine part at the linearization point lies
in `abstrErrAdaptiveFloat` at either tensor order: `abstrErrLinFloat_mem`, the adaptive reductions
only enlarging.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `κ` – tensor order
* `A` – state matrix
* `B` – input matrix
* `xs` – state expansion point
* `Rmax` – state set
* `U` – input zonotope
* `redFactor` – reduction factor
* `p` – square root precision
* `x` – state in `Rmax`
* `u` – input in `U`

## Hypotheses
* `h` – model encloses system
* `hD` – the model holds on the boxes joined with the expansion point
* `hx` – state in `Rmax`
* `hu` – input in `U`

## Conclusion
* the remainder at the state and input lies in the abstraction error
-/

-- Authors:       Claude Opus 5.5
-- Written:       10-November-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Where `fm` encloses `sys` to second order, the remainder of the linearization at `A`, `B`,
`(x✱, center(U))` at a state of `Rmax` and an input of `U` lies in `abstrErrAdaptiveFloat`. -/
theorem NonlinearSys.FloatHessModel.Encloses.abstrErrAdaptiveFloat_mem
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    (κ : ℕ) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (xs : Vec 𝕋 n) (Rmax : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 m)) (redFactor : 𝕋) (p : ℕ) {x : Vec ℝ n} {u : Vec ℝ m}
    (hD : fm.domHull Rmax.interval xs U = true) (hx : x ∈ Rmax.toSet)
    (hu : u ∈ U.toSet) : -- --- CONCL ---
    sys.f x u - (sys.f (toRealVec xs) (toRealVec U.c) + Scalar.toRealMat A *ᵥ (x - toRealVec xs)
      + Scalar.toRealMat B *ᵥ (u - toRealVec U.c)) ∈
      (fm.abstrErrAdaptiveFloat κ A B xs Rmax U redFactor p).toSet := by -- --- PROOF ---
  exact h.abstrErrLinFloat_mem κ A B xs Rmax U
    (fun Z => Zonotope.reduceAdaptive_outer Z _ _) (fun Z => Zonotope.reduceAdaptive_outer Z _ _)
    hD hx hu

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
