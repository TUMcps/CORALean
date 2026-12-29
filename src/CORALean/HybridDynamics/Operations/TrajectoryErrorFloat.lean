module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExpRemainderSquaringFloat
public import CORALean.ContDynamics.LinearSys.Operations.HalvingsFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPow
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Interval.Float.Operations.PowHi
public import CORALean.ContSet.Interval.Float.Operations.PowLo
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.ContSet.Interval.Float.Operations.SumTermsMat
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesIntervalMatStored
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.Recenter
public import CORALean.ContSet.Zonotope.Float.Operations.SmulInterval
public import CORALean.ContSet.Zonotope.Float.Operations.SumTerms
public import CORALean.Global.Float.PowDown
public import CORALean.Global.Float.PowUp
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.TrajectoryErrorSets

@[expose] public section

/-!
# The error between a linear solution and a constant-derivative one, over a floating-point scalar

`LinearSys.trajectoryError`, CORA's `linearSys/trajectoryError` [1], with all three outputs and as
CORA.cpp computes it. A coefficient that rounds is an interval, and a product with a zonotope keeps
its generators (`mtimesIntervalMatStored`, `smulInterval`). Three points differ from CORA and make
the sets smaller or keep them sound. The remainder `W` is enclosed by scaling and squaring rather
than read off a rounded `expm`, `none` past `128` halvings. The remainders of the start and of the
input are one box, and the flow correction shares the factor `[tmin, tmax]` of the series. The
coefficient and the offset are bounds along `ν` in interval arithmetic, one time for all terms.

## Inputs
* `sys` – float linear system
* `f₁` – first constant flow
* `f₂` – second constant flow
* `u` – constant input
* `R₀` – initial zonotope
* `tmin` – start of the time interval
* `tmax` – end of the time interval
* `tc` – expansion time
* `η` – Taylor order
* `ν` – normal vector of the halfspace

## Output
* the error set, the coefficient and the offset, none if the remainder has no enclosure

## References

* [1] `contDynamics/@linearSys/trajectoryError.m`
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-October-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `(1/(m + 2)!) Aⁱ`, bracketed. -/
@[step_of LinearSys.trajectoryErrorFloat]
def LinearSys.step_trajectoryErrorTerm (sys : LinearSys 𝕋 n) (i m : ℕ) : Interval (Mat 𝕋 n n) :=
  Interval.smul (MatExp.invFactorialBounds (m + 2)).inf (MatExp.invFactorialBounds (m + 2)).sup
    (Interval.matPow (Interval.point sys.A) i)

/-- `tᵐ⁺¹ − tcᵐ⁺¹` over `[tmin, tmax]`, from below and from above. -/
@[step_of LinearSys.trajectoryErrorFloat]
def LinearSys.step_trajectoryErrorPower (tmin tmax tc : 𝕋) (m : ℕ) : 𝕋 × 𝕋 :=
  (subDown (powDown tmin (m + 1)) (Interval.powHi tc (m + 1)),
    subUp (powUp tmax (m + 1)) (Interval.powLo tc (m + 1)))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `[E_err, c_tilde, d_tilde] = trajectoryError(linsys,f,u,R0,tmin,tmax,tc,order,n)`. -/
def LinearSys.trajectoryErrorFloat (sys : LinearSys 𝕋 n) (f₁ f₂ u : Vec 𝕋 n)
    (R₀ : Zonotope (Vec 𝕋 n)) (tmin tmax tc : 𝕋) (η : ℕ) (ν : Vec 𝕋 n) :
    Option (LinearSys.TrajectoryErrorSets 𝕋 n) := do
  -- 1. the remainder of the series over the interval: `E = [-W, W]`
  let sysM : LinearSys 𝕋 n := { sys with A := Interval.magnitudeMat (Interval.point sys.A) }
  let s ← sysM.halvingsFloat tmax
  let W := sys.expRemainderSquaringFloat tmax η s
  let E : Interval (Mat 𝕋 n n) := (⟨-W, W⟩ : Interval (Mat 𝕋 n n)).materialiseMat
  -- 2. the series past the linear term, for the start and for the input
  let d := LinearSys.step_trajectoryErrorPower tmin tmax tc
  let state := Zonotope.sumTerms (fun m =>                         -- for i = 2:order
    Zonotope.mtimesIntervalMatStored (sys.step_trajectoryErrorTerm (m + 2) m)
      ((Zonotope.smulInterval (powDown tmin (m + 1)) (powUp tmax (m + 1)) R₀.recenter).plus
        (Zonotope.smulInterval (d m).1 (d m).2 (Zonotope.point R₀.c)))) (η - 1)
  let input := Zonotope.sumTerms (fun m =>                         -- for i = 1:order
    Zonotope.mtimesIntervalMatStored (sys.step_trajectoryErrorTerm (m + 1) m)
      (Zonotope.smulInterval (d m).1 (d m).2 (Zonotope.point u))) η
  -- 3. the error set: the series and the flow correction times the time, and the remainders
  let ρ := (Interval.mtimesIntervalMat (Interval.smul tmax tmax E) (Interval.point u)).materialise
  let gap := (Zonotope.point f₁).plus (Zonotope.point (-f₂))
  let error := (Zonotope.smulInterval tmin tmax ((state.plus input).plus gap)).plus
    ((Interval.mtimesIntervalMat E R₀.interval).plus ρ).zonotope
  -- 4. the coefficient, `ν'(e^{At} - I - At)`
  let N : Interval (Mat 𝕋 1 n) := Interval.point fun _ j => ν j
  let term := fun i m : ℕ => (Interval.matMul N (sys.step_trajectoryErrorTerm i m)).materialiseMat
  let coef := (Interval.sumTermsMat (fun m =>
    Interval.smul (powDown tmin (m + 2)) (powUp tmax (m + 2)) (term (m + 2) m)) (η - 1)).matPlus
      (Interval.matMul N E)
  -- 5. the offset, `-ν'(the error from the start 0)`
  let col := fun x : Vec 𝕋 n => (Interval.point fun i _ => x i : Interval (Mat 𝕋 n 1))
  let along := ((Interval.sumTermsMat (fun m =>
      Interval.smul (-Interval.powHi tc (m + 1)) (-Interval.powLo tc (m + 1))
        (Interval.matMul (term (m + 2) m) (col R₀.c))) (η - 1)).matPlus
    (Interval.sumTermsMat (fun m =>
      Interval.smul (d m).1 (d m).2 (Interval.matMul (term (m + 1) m) (col u))) η)).matPlus
    (Interval.matMul N ⟨fun i _ => subDown (f₁ i) (f₂ i), fun i _ => subUp (f₁ i) (f₂ i)⟩)
  let off := (Interval.smul tmin tmax along).matPlus
    (Interval.matMul N ⟨fun i _ => ρ.inf i, fun i _ => ρ.sup i⟩)
  -- 6. the three outputs
  pure ⟨error, ⟨coef.inf 0, coef.sup 0⟩, ⟨fun _ => neg (off.sup 0 0), fun _ => neg (off.inf 0 0)⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
