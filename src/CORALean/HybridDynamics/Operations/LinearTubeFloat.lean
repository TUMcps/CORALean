module

public import CORALean.ContDynamics.LinearSys.Krylov.Operations.LyapunovCertificateFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.Operations.StandardReduceFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelAnyFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoStepFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoToZonotope
public import CORALean.ContSet.ZonoBundle.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Operations.FlowTubeFloat

@[expose] public section

/-!
# `LinearSys.tubeFloat`, the sets of a stay under `ẋ = A x + v`

The steps of the proven standard reach (`LinearSys.reachStandardSoundFloat`, [1]) as a stay of a
hybrid automaton needs them: from a bundle, one state per member, all with the enclosures of the
step size, which are computed once; up to the horizon `H`, whatever its ratio to the step size is;
and no further than the first set for which `exit` holds. The step `k` starts at `k Δt`. If the rest
`H - k Δt` is below `(1 - 2⁻³⁰) Δt`, the last step has the length of the rest, with enclosures of
its own; else it is a full one, which may pass the horizon by the rounding of `k Δt`. Every set over
a step is made from the state at its start, so no set wraps. A horizon of `0` leaves the start set.

## Inputs
* `A` – float system matrix
* `V` – float input set in the state space
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `exit` – test after which the stay ends
* `Δt` – float step size
* `ρ` – order of the varying input's solution
* `H` – horizon, rounded up
* `X₀` – float start bundle
* `fuel` – number of steps at most

## Output
* the windows of the stay; none if an enclosure is not computed or the fuel is spent

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The start of a member: its zonotope with the rounding box as generators, `Φ = I`, no input. -/
@[step_of LinearSys.tubeFloat]
def LinearSys.step_tubeStart (Z : Zonotope (Vec 𝕋 n)) : Σ m, LinearSys.VerifyZonoState 𝕋 n m :=
  let Z' := Z.absorbRoundingIfAny.materialise
  ⟨Z'.h, Z'.c, fun l j => Z'.G j l, zero, fun i j => if i = j then one else zero, zero, [],
    fun _ => zero, zero, zero, zero⟩

/-- One step of a member: the set over it, the set at its end, and the state after it. -/
@[step_of LinearSys.tubeFloat]
def LinearSys.step_tubeMember (s : Vec 𝕋 n)
    (wt : Option (Krylov.LyapunovCertificateFloat 𝕋)) (count : ℕ)
    (L : LinearSys.VerifyZonoLevel 𝕋 n p) (r : Σ m, LinearSys.VerifyZonoState 𝕋 n m) :
    Option ((Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) × Σ m, LinearSys.VerifyZonoState 𝕋 n m) :=
  match LinearSys.verifyZonoStepFloat s (fun i j : Fin n => if i = j then one else zero) wt true
      zero L r.2 with
  | none => none
  | some q => match q.sets with
    | none => none
    | some (_, Y, Ye) =>
      some ((Y.zonotope, Ye.zonotope), ⟨r.1, LinearSys.standardReduceFloat count q.state⟩)

/-- One step of every member: the bundles of the sets over it and at its end, and the states after
it. -/
@[step_of LinearSys.tubeFloat]
def LinearSys.step_tubeWindow (s : Vec 𝕋 n) (wt : Option (Krylov.LyapunovCertificateFloat 𝕋))
    (count : ℕ) (L : LinearSys.VerifyZonoLevel 𝕋 n p)
    (rs : List (Σ m, LinearSys.VerifyZonoState 𝕋 n m)) :
    Option ((ZonoBundle (Vec 𝕋 n) × ZonoBundle (Vec 𝕋 n)) ×
      List (Σ m, LinearSys.VerifyZonoState 𝕋 n m)) :=
  (rs.mapM (LinearSys.step_tubeMember s wt count L)).map fun out =>
    ((ZonoBundle.ofList (out.map fun o => o.1.1), ZonoBundle.ofList (out.map fun o => o.1.2)),
      out.map fun o => o.2)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows of the stay from `X₀` under `ẋ = A x + v`, `v ∈ V`, up to `H` or up to `exit`. -/
def LinearSys.tubeFloat (A : Mat 𝕋 n n) (V : Zonotope (Vec 𝕋 n))
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (speed : Bool)
    (exit : ZonoBundle (Vec 𝕋 n) → Bool) (Δt : 𝕋) (ρ : ℕ) (H : 𝕋) (X₀ : ZonoBundle (Vec 𝕋 n))
    (fuel : ℕ) : Option (List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  -- 1. the scales of `A` and its weight; the input as a center and generators
  let s := (MatExp.balanceScalesFloat A).sup
  let wt := cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat A P L a σ
  let V' := V.absorbRoundingIfAny.materialise
  if !(List.finRange n).all fun i => ltStrict zero (s i) then none else
  -- 2. the enclosures of the step size
  let level := fun h : 𝕋 => LinearSys.verifyZonoLevelAnyFloat A s (Interval.point fun i _ => V'.c i)
    (Interval.point fun i j => V'.G j i) h true speed
  match level Δt with
  | none => none
  | some L =>
  -- 3. the steps, the last one with the enclosures of its own length
  let count := (ρ - 1) * n
  flowTubeFloat (LinearSys.step_tubeWindow s wt count L)
    (fun h rs => (level h).bind fun L' =>
      (LinearSys.step_tubeWindow s wt count L' rs).map fun w => w.1)
    exit Δt H X₀ fuel ((List.ofFn X₀.Z).map LinearSys.step_tubeStart)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
