module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContDynamics.LinearSys.Operations.Basic
public import CORALean.ContDynamics.LinearSys.Operations.VerifyBoxOutFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoStepFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.reachStandardSoundFloat`, the standard reach with proved steps

The output sets of `ẋ = Ax + Bu`, `y = Cx`, `x(0) ∈ ⟨c, G⟩`, `u(t) ∈ ⟨u_c, G_U⟩` over `N` steps of
size `Δt`, [1]'s recurrence with proved steps: the steps are `LinearSys.verifyZonoStepFloat`, those
of the adaptive reach, their enclosures computed once. The set over a step is made from the zonotope
at its start, and the varying input's solution grows by its image under `e^{A t_k}` and is never
mapped again, so no set wraps: the reach is CORA's `standard` and its `wrapping-free` in one.
After a step the varying input's generators are reduced: all but the `(ρ - 1) n` of largest metric
join the box, which counts for the last `n` of the order `ρ`. The sets of a step still hold the
generators that it added.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `Δt` – float step size
* `ρ` – order of the varying input's solution
* `N` – number of steps

## Output
* per step the output set over it and at its end; none if an enclosure is not computed

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m k p q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The state with at most `count` generators of the varying input: the others, those of smallest
metric (stable), join the box. -/
@[step_of LinearSys.reachStandardSoundFloat]
def LinearSys.step_standardReduceFloat (count : ℕ) (st : LinearSys.VerifyZonoState 𝕋 n m) :
    LinearSys.VerifyZonoState 𝕋 n m :=
  let gir := st.P.map LinearSys.verifyGirardFloat
  let order := (List.range st.P.length).mergeSort fun i j => le (gir.getD i zero) (gir.getD j zero)
  let out := order.take (st.P.length - count)
  let red := LinearSys.verifyBoxOutFloat (st.P.zipIdx.map fun g => (g.1, !out.contains g.2)) st.b
  { st with P := red.1, b := red.2 }

/-- The remaining steps from the state `st`: per step the output set over it and at its end. -/
@[step_of LinearSys.reachStandardSoundFloat]
def LinearSys.step_standardLoopFloat (s : Vec 𝕋 n) (C : Mat 𝕋 q n)
    (cert : Option (Krylov.LyapunovCertificateFloat 𝕋)) (count : ℕ)
    (L : LinearSys.VerifyZonoLevel 𝕋 n p) : ℕ → LinearSys.VerifyZonoState 𝕋 n m →
      Option (List (LinearSys.VerifyZono 𝕋 q × LinearSys.VerifyZono 𝕋 q))
  | 0, _ => some []
  | N + 1, st =>
    match LinearSys.verifyZonoStepFloat s C cert true zero L st with     -- the shared step
    | none => none
    | some r =>
      match r.sets, LinearSys.step_standardLoopFloat s C cert count L N
          (LinearSys.step_standardReduceFloat count r.state) with
      | some (_, Y, Ye), some rest => some ((Y, Ye) :: rest)
      | _, _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The output sets over the `N` steps of size `Δt` and at their ends: the scales, the input's
boxes, the enclosures of the step size once, then the steps. -/
def LinearSys.reachStandardSoundFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (Δt : 𝕋) (ρ N : ℕ) :
    Option (List (LinearSys.VerifyZono 𝕋 q × LinearSys.VerifyZono 𝕋 q)) :=
  -- 1. the scales, the weight, the input's boxes `[B u_c]` and `[B G_U]`
  let s := MatExp.balanceScalesFloat A
  let wt := cert.map fun (P, L, a, σ) => Krylov.lyapunovCertificateFloat A P L a σ
  let u₀ : Interval (Mat 𝕋 n 1) :=
    (⟨matMulDown Bm fun j _ => uc j, matMulUp Bm fun j _ => uc j⟩ : Interval _).materialiseMat
  let MU : Interval (Mat 𝕋 n p) := (⟨matMulDown Bm GU, matMulUp Bm GU⟩ : Interval _).materialiseMat
  if !(List.finRange n).all fun i => ltStrict zero (s i) then none else
  -- 2. the enclosures of the step size, once
  match LinearSys.verifyZonoLevelFloat A s u₀ MU Δt true with
  | none => none
  | some L =>
  -- 3. the steps, `⟨c, G⟩` and `Φ = I` at `t = 0`; the box counts as `n` of the `ρ n` generators
  LinearSys.step_standardLoopFloat s C wt ((ρ - 1) * n) L N
    ⟨c, G, zero, fun i j => if i = j then one else zero, zero, [], fun _ => zero, zero, zero,
      zero⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
