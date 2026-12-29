module

public import CORALean.ContDynamics.NonlinearSys.Operations.AbstrErrAdaptiveFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.Reduce

@[expose] public section

/-!
# How far a step of the inner reach is from its linearization, in floats

The error set of [1, Alg. 1], lines 5-13, under the constant input `u`. The outer step with its
error loop (`linReachLoopFloat`) from the box `X` of the start set gives a set that holds every run
of the step; over it the linearization remainder is taken again, and one linear step from the
expansion point `xs` alone, with the field at `xs` and that remainder as input, gives the set `Z` of
all `x(Δt) - e^{AΔt}(x(0) - xs)`. The trees must be regular on a box a little wider than the outer
set, by `1/16` of its width, so that the runs exist.

## Inputs
* `p` – depth of the elementary functions
* `g` – trees of the system
* `u` – constant input
* `options` – options of the linear step
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound
* `X` – box of the start set
* `abstrerr` – the last step's abstraction error

## Output
* the matrix of the linearization, its point, the set `Z` and the abstraction error, or none

## References

* [1] [M. Wetzlinger, A. Kulmburg and M. Althoff. "Inner Approximations of Reachable Sets for
      Nonlinear Systems using the Minkowski Difference". IEEE Control Systems Letters,
      2024.](../../../../../references/2024/wetzlinger-lcss-inner-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A box around `I` that holds it in its interior: wider by `1/16` of the width and `2⁻⁴⁰`. -/
@[step_of NonlinearSys.innerErrorFloat]
def NonlinearSys.step_innerWider (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  let w := fun i => addUp (half^[4] (subUp (I.sup i) (I.inf i))) (half^[40] one)
  ⟨fun i => subDown (I.inf i) (w i), fun i => addUp (I.sup i) (w i)⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(A, xs, Z, abstrerr)` of the step from the box `X` under the input `u`, or `none` if the outer
step fails or a tree is not certified regular. -/
def NonlinearSys.innerErrorFloat (p : ℕ) (g : Fin n → DynExpr 𝕋) (u : Vec 𝕋 m)
    (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ) (X : Interval (Vec 𝕋 n))
    (abstrerr : Vec 𝕋 n) : Option (Mat 𝕋 n n × Vec 𝕋 n × Zonotope (Vec 𝕋 n) × Vec 𝕋 n) := do
  let fm := NonlinearSys.dynModelFloat p n m g
  let U := Zonotope.point u
  let R := X.zonotope.materialise
  -- 1. every run of the step lies in `S`, and the trees are regular around it
  let S ← fm.linReachLoopFloat U options enlarge fuel R abstrerr
  let I := (S.1.reduce options.ρ).materialise.interval
  guard (∀ i, (g i).isRegularCheck p (NonlinearSys.step_innerWider I) U.interval = true)
  -- 2. the linearization of the outer step
  let xs := (Interval.point (fm.linPointFloat options.Δt R U).1).materialise.inf
  let A := (Interval.point (fm.linearizeFloat xs u).1).materialiseMat.inf
  let B := (Interval.point (fm.linearizeFloat xs u).2).materialiseMat.inf
  guard (fm.domHull S.1.interval xs U = true)
  -- 3. the field at `xs` and the remainder over the outer set
  let Vbase := ((fm.f (Interval.point xs) (Interval.point u)).zonotope ⊞
    Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B (Recenter.recenter U)).materialise
  let V := Vbase ⊞ (fm.abstrErrAdaptiveFloat 2 A B xs S.1 U one 0)
  -- 4. one linear step from `xs` alone
  let Z ← NonlinearSys.oneStepFloat A xs V (Zonotope.point xs) options
  pure (A, xs, Z.2.materialise, S.2.2)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
