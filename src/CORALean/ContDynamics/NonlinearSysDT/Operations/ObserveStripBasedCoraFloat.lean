module

public import CORALean.ContDynamics.LinearSysDT.Operations.ObserveStripBasedCoraFloat
public import CORALean.ContDynamics.NonlinearSysDT.Operations.LinReachFloat

@[expose] public section

/-!
# CORA.cpp's strip-based observers of a nonlinear discrete-time system, in floats

`NonlinearSysDT::observe` of CORA.cpp (FRad-A, FRad-B, VolMin-B): the strip-based observer of
`LinearSysDT.observeStripBasedCoraFloat` with the prediction `A R + d` replaced by one step of the
nonlinear system (`NonlinearSysDT.linReachFloat`, linearized at the centers, reduced to the order
`ρ`) at the known input. `X₀` is cut by `y(0)`, then the prediction `linReach(R, u(k)) + W` by
`y(k+1)`, reduced to the order `ρ` [1, Eq. 4]. The output equation is linear, `y = C x + D u + k +
v`, and `y` holds the measurements without `D u + k`.

## Inputs
* `fm` – float model of the state equation
* `κ` – tensor order
* `oe` – order of the deviations in the remainder
* `ρ` – order of the estimates
* `C` – the output matrix
* `cut` – the cut of the steps
* `X₀` – the initial zonotope
* `W` – the disturbance zonotope
* `V` – the noise zonotope
* `u` – the input of each step, as a set
* `y` – boxes of the measurements without the known part of the output

## Output
* the estimates, one per measurement; `none` where a step leaves the domain of the model

## References

* [1] [M. Althoff. "Guaranteed State Estimation in CORA 2021". 8th International Workshop on Applied
      Verification of Continuous and Hybrid Systems (ARCH21),
      2021.](../../../../../references/2021/althoff-arch-state-estimation.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cut of step `k` of `Z` by the measurement `y`: the first estimate of the linear observer
from `Z`, at the cut of step `k`. -/
@[step_of NonlinearSysDT.observeStripBasedCoraFloat]
def NonlinearSysDT.step_observeCutCoraFloat (C : Mat 𝕋 p n)
    (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p) (V : Zonotope (Vec 𝕋 p)) (k : ℕ)
    (Z : Zonotope (Vec 𝕋 n)) (y : Interval (Vec 𝕋 p)) : Zonotope (Vec 𝕋 n) :=
  let at_k : LinearSysDT.ObserveStripCutCora 𝕋 n p := match cut with     -- the cut of step `k`
    | .alamoFRad => .alamoFRad
    | .columns L => .columns fun _ => L k
    | .gain L => .gain fun _ => L k
    | .bravo choice => .bravo fun _ => choice k
  (LinearSysDT.observeStripBasedCoraFloat (fun _ _ => zero) C at_k Z
    (Zonotope.point fun _ => zero) V 0 [y] []).headD Z

/-- The estimates after the first: the step of the system from the last one plus `W`, cut by the
next measurement and reduced, the cut of step `k` first. -/
@[step_of NonlinearSysDT.observeStripBasedCoraFloat]
def NonlinearSysDT.step_observeRunCoraFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m)
    (κ oe ρ : ℕ) (cut : ℕ → Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 p) → Zonotope (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Zonotope (Vec 𝕋 m) × Interval (Vec 𝕋 p)) →
      Option (List (Zonotope (Vec 𝕋 n)))
  | _, _, [] => some []
  | k, R, (U, y) :: rest =>
    (NonlinearSysDT.linReachFloat fm κ oe ρ U R).bind fun S =>
      let predicted := Zonotope.materialise (Zonotope.plus S.1 W)
      let R' := Zonotope.materialise (Zonotope.reduceGirard (cut k predicted y) ρ)
      (NonlinearSysDT.step_observeRunCoraFloat fm κ oe ρ cut W (k + 1) R' rest).map (R' :: ·)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The estimates, one per measurement: `X₀` cut by the first, then the cut predictions. -/
def NonlinearSysDT.observeStripBasedCoraFloat (fm : NonlinearSys.FloatThirdModel 𝕋 n m)
    (κ oe ρ : ℕ) (C : Mat 𝕋 p n) (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p)
    (X₀ W : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 p)) (u : List (Zonotope (Vec 𝕋 m)))
    (y : List (Interval (Vec 𝕋 p))) : Option (List (Zonotope (Vec 𝕋 n))) :=
  let cutAt := NonlinearSysDT.step_observeCutCoraFloat C cut V
  match y with
  | [] => some []
  | y₀ :: ys =>
    let R₀ := cutAt 0 X₀ y₀
    (NonlinearSysDT.step_observeRunCoraFloat fm κ oe ρ cutAt W 1 R₀ (u.zip ys)).map (R₀ :: ·)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
