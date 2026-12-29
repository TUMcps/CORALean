# contDynamics/@nonlinParamSys

CORA methods of `contDynamics/@nonlinParamSys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NonlinParamSys`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `display` | out-of-scope | n/a — plotting/display |  |
| `estimateParameter` | out-of-scope | n/a — solver-dependent | result determined by `fmincon` |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `getfcn` | out-of-scope | n/a — matlab-runtime |  |
| `initReach` | float | [`NonlinParamSys.WithSteps.reachUnion`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ReachUnion.lean), [`NonlinParamSys.WithSteps.reachUnion_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/ReachUnionOuter.lean), [`NonlinParamSys.WithSteps.reachUnionExact`](../../../src/CORALean/ContDynamics/NonlinParamSys/Definitions/ReachUnionExact.lean) · float: [`NonlinParamSys.reachFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ReachFloat.lean), [`NonlinParamSys.reachFloat_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/ReachFloatOuter.lean), [`NonlinParamSys.paramStepFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ParamStepFloat.lean), [`NonlinParamSys.dynModelFloat_paramStepFloat_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/DynModelFloatParamStepFloatOuter.lean) | route a — the lift of the parameter to states runs in floats: the initial set is the float product `X₀ × P`, the run is `NonlinearSys.FloatModel.reachFloat` of a `FloatModel` of the lifted field (`augment`), each window projected back; outer against every constant-parameter run (`IsConstTrajectory`), the real layer's own statement. Parameters lifted to states (`augment`), not CORA's parametric linearisation; the outer theorem is stated against the NonlinParamSys semantics (every `IsConstTrajectory` with a parameter in `P`), not only the augmented system |
| `linearize` | float | [`NonlinParamSys.linearize`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/Linearize.lean), [`NonlinParamSys.linearize_f_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeFMem.lean), [`NonlinParamSys.linearize_jacobianX_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeJacXMem.lean), [`NonlinParamSys.linearize_jacobianU_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeJacUMem.lean), [`NonlinParamSys.jacobianFamily_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/JacobianFamilyMem.lean), [`NonlinParamSys.linearize_f_counterexample`](../../../src/CORALean/ContDynamics/NonlinParamSys/Counterexamples/LinearizeF.lean), [`NonlinParamSys.linReachCora`](../../../src/CORALean/ContDynamics/NonlinParamSys/Counterexamples/LinReachCora.lean), [`NonlinParamSys.linReachCora_misses_counterexample`](../../../src/CORALean/ContDynamics/NonlinParamSys/Counterexamples/LinReachCora.lean), [`NonlinParamSys.linReachCora_remainder_zero`](../../../src/CORALean/ContDynamics/NonlinParamSys/Counterexamples/LinReachCoraRemainderZero.lean) · float: [`NonlinParamSys.FloatModel.linearizeFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/LinearizeFloat.lean), [`NonlinParamSys.FloatModel.step_linearizeFFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/LinearizeFloat.lean), [`NonlinParamSys.FloatModel.Encloses`](../../../src/CORALean/ContDynamics/NonlinParamSys/Definitions/FloatModel.lean), [`NonlinParamSys.FloatModel.linearizeFloat_f_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeFloatF.lean), [`NonlinParamSys.FloatModel.linearizeFloat_jacobianX_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeFloatJacX.lean), [`NonlinParamSys.FloatModel.linearizeFloat_jacobianU_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeFloatJacU.lean), [`NonlinParamSys.linearizeParamFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/LinearizeParamFloat.lean), [`NonlinParamSys.linearizeParamFloat_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeParamFloatMem.lean) | Partial: the `paramInt` interval branch, outer. `linearize` splits `f` as `parametricDynamicFile` does, `f(x, u, 0)` and the differences to the unit vectors, normalizes the box and returns the point, the zonotope `zf` of the constant term and the matrix zonotopes `zA`, `zB` of the Jacobians. For a `f` affine in `p` (`hAff`) and differentiable, `f(x*, u*, p)`, `∂f/∂x` and `∂f/∂u` at every `p` of the box lie in `zf`, `zA`, `zB` (`linearize_f_mem`, `linearize_jacobianX_mem`, `linearize_jacobianU_mem`, from `jacobianFamily_mem`). Real layer (`noncomputable`: real Jacobians by `fderiv`). cora-issue — CORA's `derivatives.m` builds the parameter dependence as if `f = f₀ + ∑ pᵢ fᵢ`, so `linearize` misses states whenever `f` is not affine in `p` (counterexample theorem `NonlinParamSys.linearize_f_counterexample`). `'linRem'`: see Details. Details below. |
| `nonlinParamSys` | proved | [`NonlinParamSys.toNonlinearSys`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ToNonlinearSys.lean), [`NonlinParamSys.IsTrajectory.toNonlinearSys`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/IsTrajectoryToNonlinearSys.lean) | conversion to `NonlinearSys`: every trajectory is one of the image |
| `post` | float | [`NonlinParamSys.WithSteps.reachUnion`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ReachUnion.lean), [`NonlinParamSys.WithSteps.reachUnion_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/ReachUnionOuter.lean), [`NonlinParamSys.WithSteps.reachUnionExact`](../../../src/CORALean/ContDynamics/NonlinParamSys/Definitions/ReachUnionExact.lean) · float: [`NonlinParamSys.reachFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ReachFloat.lean), [`NonlinParamSys.reachFloat_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/ReachFloatOuter.lean), [`NonlinParamSys.paramStepFloat`](../../../src/CORALean/ContDynamics/NonlinParamSys/Operations/ParamStepFloat.lean), [`NonlinParamSys.dynModelFloat_paramStepFloat_outer`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/DynModelFloatParamStepFloatOuter.lean) | route a — the lift of the parameter to states runs in floats: the initial set is the float product `X₀ × P`, the run is `NonlinearSys.FloatModel.reachFloat` of a `FloatModel` of the lifted field (`augment`), each window projected back; outer against every constant-parameter run (`IsConstTrajectory`), the real layer's own statement. Parameters lifted to states (`augment`), not CORA's parametric linearisation; the outer theorem is stated against the NonlinParamSys semantics (every `IsConstTrajectory` with a parameter in `P`), not only the augmented system |
| `simulate` | — | — | R-CTSIM: calls `ode45` |

## Details

**`initReach`, `post` — CORA's own step.** `NonlinParamSys.paramStepFloat` is the step of CORA's
parametric linearization in floats, for a field given by expression trees. `linearizeSetsFloat` ([`NonlinParamSys.linearizeSetsFloat_mem`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/LinearizeSetsFloatMem.lean)) holds
`[∂f/∂x f]` and `∂f/∂u` at every parameter by the derivatives with respect to `p`, so `f` need not be affine
in `p`. The step is that of the states with a one appended (see `initReach_inputDependence` in
[linParamSys.md](linParamSys.md)), with the remainder guessed until it holds
([`NonlinParamSys.paramStepFloat_remainder`](../../../src/CORALean/ContDynamics/NonlinParamSys/Theorems/ParamStepFloatRemainder.lean)). The theorem is for a parameter that is constant
over the step; `'linRem'` and parameters that vary in time are not covered.

**`linearize` — cora-issue account.** CORA's `@contDynamics/derivatives.m` (`aux_parametric`) builds
`parametricDynamicFile` and the Jacobians of a `nonlinParamSys` with uncertain parameters from
`f(x, u, 0)` and the differences `f(x, u, eᵢ) - f(x, u, 0)` to the unit vectors, i.e. as if
`f = f₀ + ∑ pᵢ fᵢ`, and `@nonlinParamSys/linearize.m` builds the zonotope `zf` of the constant term
and the matrix zonotopes `zA`, `zB` of the Jacobians from them. The class is documented for a
general `ẋ = f(x, u, p)` and nothing checks that `f` is affine in `p`: the `try` of `aux_parametric`
catches symbolic failures only, and the comment names the assumption in a helper. For `ẋ = p²` and
`p ∈ [1, 2]` the split is `f₀ = 0`, `f₁ = 1`, and `zf` is `[1, 2]`, while `f(x*, u*, 2) = 4` is not
in it (read from the source). It reaches the documented use: `reach` of a `nonlinParamSys`
with an interval `paramInt` goes `@contDynamics/linReach.m` (line 57, the
`isa(sys,'nonlinParamSys') && isa(params.paramInt,'interval')` branch) → `linearize` →
`initReach_inputDependence`, so the reachable set can miss states whenever `f` is not affine in `p`.

**`linearize` — cora-issue account, continued.** For `ẋ = p²`, `p ∈ [1, 2]`, from the point `x₀`:
`zA = zB = 0`, `zf = [1, 2]`, the Lagrange remainder is `0` (`f` does not depend on `x` or `u`, the
Hessian vanishes), so after a step `r` the set is `x₀ + r [1, 2]` (time-point and time-interval
set), while the run at `p = 2` is at `x₀ + 4 r`. Formalized with the affine hypothesis and the three
inclusions (`NonlinParamSys.linearize_f_mem`, `linearize_jacobianX_mem`, `linearize_jacobianU_mem`),
the counterexample (`NonlinParamSys.linearize_f_counterexample`), and the propagation: one step of
`linReach` (`NonlinParamSys.linReachCora`, `linearize` then the corrected
`initReachInputDependence`, then the translation back and `Rerror`) misses the state of the `p = 2`
run (`NonlinParamSys.linReachCora_misses_counterexample`), the remainder being zero
(`NonlinParamSys.linReachCora_remainder_zero`). The remainder is `0` for this `f`
([`NonlinParamSys.linReachCora_remainder_zero`](../../../src/CORALean/ContDynamics/NonlinParamSys/Counterexamples/LinReachCoraRemainderZero.lean)).

**`linearize` — what the model leaves out.** The model leaves out the time-varying input
`zB (U + uTrans - p.u)`, the choice of the linearization point and the tightening loop of `Rerror`.
`initReachInputDependence` is the corrected variant, which for the zero `zA` here equals CORA's.

**`linearize` — float layer.** Float layer: `FloatModel.linearizeFloat` evaluates a user-supplied
`FloatModel` (interval extensions of `f`, `∂f/∂x`, `∂f/∂u` over state, input and parameter boxes,
tied to the real field by `Encloses`) at the point boxes of the expansion point over the parameter
box `P`, with the center `P.center` rounded up. It returns, as the real `linearize` does, a
`LinParamSys` over interval matrices (the set family the float `LinParamSys.reachFloat` runs on).
The Jacobians' enclosures are `A` and `B`, and the constant is the real value of the stored center
of the constant term's enclosure `FloatModel.step_linearizeFFloat`, with `(p.x, p.u, p.p)`. The real
`f(x*, u*, p)` and both Jacobians at every `p` of `P` lie in `step_linearizeFFloat` and in the
returned system's `A` and `B` (`_f_mem`, `_jacobianX_mem`, `_jacobianU_mem`).

**`linearize` — float layer, continued.** Interval enclosures replace the zonotopes `zf`, `zA`,
`zB`, and unlike the real layer and CORA the float statement needs no affinity in `p`: the model
encloses `f` over the box, so `linearize_f_counterexample` does not arise (the enclosure is as sound
as the supplied `Encloses`, checked by no run). Not carried: the numeric-`p` branch, which is
`NonlinearSys.linearize` at the fixed `p` (`jacobian_freeParam`), the `'linRem'` option
(`lin_error2dAB`), and CORA's packaging of the input set `zB (U + uTrans - p.u)` and the constant
input `zf + Ucenter`.


**`linearize` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for x' = p², p in [1, 2], from zonotope(0, 0.001), one step of 0.1, the time-point set is [0.099, 0.201], while the runs at p = 2 end in [0.399, 0.401]. For x1' = x1², x2' = -x1² from `zonotope([0;0],[1;0])` with `alg = 'linRem'` the set does not contain the end (1.111, -0.111) of the run from (1, 0); the set of `alg = 'lin'` does (confirmed).

**`linearize` — cora-issue, `'linRem'`.** `lin_error2dAB` returns bounds `dA`, `dB` of the Lagrange remainder per matrix entry, and `linearize` appends each whole matrix as one generator (`cat(3,zA.G,dA)`, l. 99-101). All entries then share one factor, which in a `linParamSys` is constant over the step for constant parameters. The entries depend on the state on their own, so the set can miss states. No Lean witness for this option.
