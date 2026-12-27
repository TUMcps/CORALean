module

public import CORALean.ContDynamics.LinearSysDT.Operations.ErrMatFloat
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Mtimes
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesIntervalMatStored
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's intersection-free observers, in floats

CORA.cpp's observers by set propagation (`priv_observe_intersection_free`: PRad-E, Nom-G, FRad-C) in
its order, so that a run at nearest is CORA.cpp's bit for bit; in directed rounding the errors go
into the error boxes and the estimates hold the state (`observePropagationCoraFloat_outer`). The
first estimate is `X₀`, then `R ↦ reduce((A - L C) R + (d(k) + L y(k)) + (-L) V + W, ρ)` [1, Eq. 6],
Girard's reduction, with the data of `LinearSysDT.observeDataCoraFloat`.
`LinearSysDT.observePropagationFloat` is CORA's form (no `c`, `D`, `k`) in directed rounding. The
gain of step `k` is an argument: a fixed one, or FRad-C's `A P Cᵀ (C P Cᵀ + F Fᵀ)⁻¹` [2, Prop. 2], a
linear solve and so an input.

## Inputs
* `A` – the state matrix
* `C` – the output matrix
* `L` – the gain of step `k`
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope, mapped by `E`
* `V` – the noise zonotope, mapped by `F`
* `ρ` – the order of the estimates
* `y` – boxes of the measurements without the known part of the output
* `d` – boxes of the known parts of the steps

## Output
* the estimates, one per measurement

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
* [2] [A. Alanwar, J. J. Rath, H. Said, K. H. Johansson and M. Althoff. "Distributed Set-Based
      Observers Using Diffusion Strategies". Journal of the Franklin Institute,
      2023.](../../../../../references/2023/alanwar-jfi-diffusion-observers.md)
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   27-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSysDT

/-- One step: `(A - L C) R`, plus the point `d + L y`, plus `(-L) V`, plus `W`. -/
@[step_of LinearSysDT.observePropagationCoraFloat]
def step_propagateCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : Mat 𝕋 n p)
    (W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (R : Zonotope (Vec 𝕋 n))
    (y : Interval (Vec 𝕋 p)) (d : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let M := (LinearSysDT.errMatFloat A L C).materialiseMat
  let known := (d.plus (Interval.mtimesIntervalMat (Interval.point L) y)).materialise
  Zonotope.plus (Zonotope.plus (Zonotope.plus
    (Zonotope.mtimesIntervalMatStored M R) (Zonotope.pointIn known))
    (Zonotope.mtimes (-L) V)) W

/-- The estimates after the first, step `k` at the gain `L k`, each reduced to the order `ρ`. -/
@[step_of LinearSysDT.observePropagationCoraFloat]
def step_runPropagationCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : ℕ → Mat 𝕋 n p)
    (W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Interval (Vec 𝕋 p) × Interval (Vec 𝕋 n)) →
      List (Zonotope (Vec 𝕋 n))
  | _, _, [] => []
  | k, R, (y, d) :: rest =>
    let R' := Zonotope.materialise
      (Zonotope.reduceGirard (Zonotope.materialise (step_propagateCoraFloat A C (L k) W V R y d)) ρ)
    R' :: step_runPropagationCoraFloat A C L W V ρ (k + 1) R' rest

end LinearSysDT


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one per measurement: `X₀`, then the propagated sets. Step `k` reads the
measurement `y(k)` and the known part `d(k)`. -/
def LinearSysDT.observePropagationCoraFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 p n) (L : ℕ → Mat 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (ρ : ℕ)
    (y : List (Interval (Vec 𝕋 p))) (d : List (Interval (Vec 𝕋 n))) : List (Zonotope (Vec 𝕋 n)) :=
  X₀ :: LinearSysDT.step_runPropagationCoraFloat A C L W V ρ 0 X₀ (y.zip d)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
