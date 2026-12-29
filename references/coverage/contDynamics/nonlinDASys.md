# contDynamics/@nonlinDASys

CORA methods of `contDynamics/@nonlinDASys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NonlinDASys`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `consistentInitialState` | float | [`NonlinDASys.consistentInitialState`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ConsistentInitialState.lean), [`NonlinDASys.consistentInitialState_spec`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ConsistentInitialStateSpec.lean), [`newtonIterate`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/NewtonIterate.lean), [`newtonIterate_spec`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonIterateSpec.lean) · float: [`NonlinDASys.FloatModel.consistentInitialStateFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ConsistentInitialStateFloat.lean), [`NonlinDASys.FloatModel.Encloses.consistentInitialStateFloat_root`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ConsistentInitialStateFloatRoot.lean), [`NonlinDASys.newtonTestFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/NewtonTestFloat.lean), [`NonlinDASys.newtonTestFloat_sound`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonTestFloatSound.lean), [`NonlinDASys.FloatModel`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/FloatModel.lean) | Real side: Newton's method on `g(x₀, ·, u₀)` with the Jacobian block `F` a parameter and a fuel in place of CORA's unbounded loop. The theorem is CORA's stopping test, on the *step*: the returned point is `y + Δy` with `‖Δy‖₂ < tol` and, where `F` is invertible, `F Δy = -g(x₀, y, u₀)`; it is not a root of `g`, and the residual is not what the loop tests. Details below. |
| `display` | out-of-scope | n/a — plotting/display |  |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `getfcn` | out-of-scope | n/a — matlab-runtime |  |
| `initReach` | proved | [`NonlinDASys.initReach`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/InitReach.lean), [`NonlinDASys.IsTrajectory.initReach_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/InitReachOuter.lean), [`NonlinDASys.LinPoint.Certifies`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/LinPointCertifies.lean), [`Zonotope.split_union`](../../../src/CORALean/ContSet/Zonotope/Real/Theorems/SplitUnion.lean) | formalized on the corrected `NonlinDASys.linReach`. `linReach` on every start set, and a set `select` names a generator of halved by `Zonotope.split` and run again, `fuel` levels deep (CORA recurses without bound). the halves cover their parent (`split_union`). Real layer, not float, as `linReach`. cora-issue — CORA's `@nonlinDASys/initReach.m:66` calls `linReach` with five arguments where `linReach.m` declares six, so the run aborts at the first step that would split, and the algebraic linearization error has the wrong sign (see the `linReach` row) ([`NonlinDASys.aux_linError_abs_quad_le`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinErrorOuter.lean), [`NonlinDASys.linErrorCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinErrorCora.lean), [`NonlinDASys.linReachCora_misses_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCora.lean)). Details below. |
| `linReach` | float | [`NonlinDASys.linReach`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReach.lean), [`NonlinDASys.IsTrajectory.linReach_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinReachOuter.lean), [`NonlinDASys.IsTrajectory.toLinearSys`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/IsTrajectoryToLinearSys.lean), [`NonlinDASys.linError`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinError.lean), [`NonlinDASys.linError_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinErrorOuter.lean), [`NonlinDASys.linReachCora`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCora.lean), [`NonlinDASys.linReachCora_misses_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCora.lean), [`NonlinDASys.linReachCompCora`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCompCora.lean), [`NonlinDASys.linReachCompCora_misses_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCompCora.lean), [`NonlinDASys.linErrorFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinErrorFloat.lean) · float: [`NonlinDASys.linReachLoopFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReachLoopFloat.lean), [`NonlinDASys.linReachLoopFloat_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinReachLoopFloatOuter.lean), [`NonlinDASys.algBoundFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/AlgBoundFloat.lean), [`NonlinearSys.FloatHessModel.Encloses.algBoundFloat_mem`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/AlgBoundFloatMem.lean), [`NonlinDASys.reducedAt`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/ReducedAt.lean), [`NonlinearSys.FloatHessModel.Encloses.algModel`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/AlgModelEncloses.lean) | Outer: a run on `[0, Δt]` confined to a region `R^z` over which `Verror` holds every consistent point's error `ℓᵈ - C F⁻¹ ℓᵃ` and `Verror_y` the constraint's `ℓᵃ` is in the time-point set at `Δt`, and its `x` and `(x, y)` in the time-interval and joint sets throughout (`linReach_outer`, through `toLinearSys`: the shifted run is a run of the linear system). Formalized corrected, as CORALean does it: `priv_linearize`'s linear system `Ã x̃ ⊕ w ⊕ B̃ (U ⊕ (-u*))` run by `LinearSys.oneStep` from `Rinit - x*`, moved back by `x*`, and the algebraic set the second component of the joint set `jointReachSet` (Prop. 2). cora-issue — CORA adds the algebraic linearization error with the wrong sign, and its compositional step uses local blocks `Csub*pinv(Fsub)` ([`NonlinDASys.linErrorCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinErrorCora.lean)). Details below. |
| `linReach_adaptive` | proved | [`NonlinDASys.linReachAdaptive`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReachAdaptive.lean), [`NonlinDASys.step_passAdaptive`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReachAdaptive.lean), [`NonlinDASys.step_errorLoopAdaptive`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReachAdaptive.lean), [`NonlinDASys.abstractionErrorAdaptive`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/AbstractionErrorAdaptive.lean), [`NonlinDASys.abstractionErrorAdaptive_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/AbstractionErrorAdaptiveOuter.lean), [`NonlinDASys.linReachAt`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReachAt.lean), [`NonlinDASys.IsTrajectory.linReachAt_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinReachAtOuter.lean), [`NonlinDASys.IsTrajectory.linReachAdaptive_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinReachAdaptiveOuter.lean), [`NonlinDASys.linReach`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/LinReach.lean), [`NonlinDASys.IsTrajectory.linReach_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/LinReachOuter.lean) | Outer: an accepted pass's sets are `linReach` at the pass's errors and step (`linReachAt`), so a run on `[0, Δt]` certified by them (`LinPoint.Certifies`, the hypotheses of `linReach_outer`: confinement to a region over which the errors hold, `u* ∈ U`, `0 ∈ Verror`, `F⁻¹F = I`) is in its time-point, time-interval and joint sets (`linReachAt_outer`, `linReachAdaptive_outer`). Real layer (`noncomputable`: `oneStep` at the real matrix exponential), not float. cora-issue — the algebraic linearization error has the wrong sign here as in the fixed-step pass (see the `linReach` row) ([`NonlinDASys.linErrorCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinErrorCora.lean)). Details below. |
| `nonlinDASys` | proved | [`NonlinDASys`](../../../src/CORALean/ContDynamics/NonlinDASys/NonlinDASys.lean), [`NonlinDASys.IsTrajectory`](../../../src/CORALean/ContDynamics/NonlinDASys/NonlinDASys.lean), [`NonlinDASys.IsTrajectory.toNonlinearSys`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/IsTrajectoryToNonlinearSys.lean), [`NonlinearSys.IsTrajectory.toNonlinDASys`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/IsTrajectoryOfNonlinearSys.lean), [`NonlinDASys.exists_localReduction`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ExistsLocalReduction.lean) | `f`, `g` and the output equation `h` over ℝ, the output dimension a field (CORA's default output, the state, is `h x y u = x`). Index 1 (`∂g/∂y` invertible, [`NonlinDASys.IsIndex1`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/IsIndex1.lean)) is a hypothesis, not a field; globally the algebraic variable is eliminated through a caller-supplied [`NonlinDASys.ReducedModel`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/ReducedModel.lean) (`g(x, h(x,u), u) = 0` and the only solution), whose trajectories are exactly those of the reduced ODE; `exists_localReduction` gives such an `h` only locally, by the implicit function theorem |
| `outputSet` | float | [`NonlinDASys.outputSetLinear`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/OutputSetLinear.lean), [`NonlinDASys.outputSetLinear_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/OutputSetLinearOuter.lean), [`NonlinDASys.outputSetLinearCora`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/OutputSetLinearCora.lean), [`NonlinDASys.outputSetLinearCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/OutputSetLinearCora.lean) · float: [`NonlinDASys.OutputFloatModel.outputSetLinearFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/OutputSetLinearFloat.lean), [`NonlinDASys.OutputFloatModel.outputSetLinearFloat_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/OutputSetLinearFloatOuter.lean), [`NonlinDASys.OutputFloatModel`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/OutputFloatModel.lean) | Same linear-output branch as the real row (the second and third order terms are not defined); Partial: the linear branch (`out_isLinear`), where the second and third order terms are `0`; the Hessian and third-order branches (`tensorOrderOutput` 2 and 3) are not formalized. Real layer (`noncomputable`: real Jacobians by `fderiv`; `h` is the system's own output equation). cora-issue — CORA's `@nonlinDASys/outputSet.m` linearizes the output only in `x` for a system with algebraic variables, so for `h(x,y,u) = y` the output set is the single point `p_y`; Formalized as the linear branch (`NonlinDASys.outputSetLinearCora`) with a counterexample theorem for any `R`, and corrected (`NonlinDASys.outputSetLinear`, with a term in each of `R`, `R_y`, `U`) with its outer theorem. Third order also drops terms (see Details). Details below. |
| `post` | float | [`NonlinDASys.WithSteps.reachUnion`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ReachUnion.lean), [`NonlinDASys.WithSteps.reachUnion_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachUnionOuter.lean), [`NonlinDASys.WithSteps.reachUnionExact`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/ReachUnionExact.lean), [`NonlinDASys.WithSteps.reachYUnion_subset_image`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachYUnionSubsetImage.lean) · float: [`NonlinDASys.reachFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ReachFloat.lean), [`NonlinDASys.reachFloat_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachFloatOuter.lean), [`NonlinDASys.reachLoopFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ReachLoopFloat.lean), [`NonlinDASys.reachLoopFloat_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachLoopFloatOuter.lean), [`NonlinDASys.AlgRelation.algSet`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/AlgSet.lean), [`NonlinDASys.AlgRelation.Holds.mem_algSet`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/MemAlgSet.lean), [`NonlinDASys.dynModelFloat_reachLoopFloat_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/DynModelFloatReachLoopFloatOuter.lean) | route a — the reduced ordinary system runs as `NonlinearSys.FloatModel.reachFloat` from a `FloatModel` of the reduced field `x ↦ f(x, h(x, u), u)`; outer against every trajectory of the algebraic system (`reachFloat_outer`), the algebraic variable eliminated through the supplied `ReducedModel` as at the real layer. Reduced-model route, not CORA's algorithm: the algebraic variable is eliminated through a supplied `ReducedModel` and the `NonlinearSys` re-linearization run is used; CORA's own `post`, `initReach` on the linearized DAE with an algebraic error term, is formalized at the real layer only (rows `initReach`, `linReach`) and not linked here, as it does not run in floats. The outer theorem is stated against the DAE semantics (every `IsTrajectory` of `f`, `g`); `y` lies in `h` of the state union times `U` |
| `reach_adaptive` | proved | [`NonlinDASys.reachAdaptive`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ReachAdaptive.lean), [`NonlinDASys.reachAdaptiveLoop`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/ReachAdaptiveLoop.lean), [`NonlinDASys.reachAdaptive_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachAdaptiveOuter.lean), [`NonlinDASys.reachAdaptiveLoop_outer`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/ReachAdaptiveLoopOuter.lean), [`NonlinDASys.AdaptTuning`](../../../src/CORALean/ContDynamics/NonlinDASys/Definitions/AdaptTuning.lean) | formalized on the corrected `NonlinDASys.linReachAdaptive` (see `linReach_adaptive`). Outer: a run on `[0, T]`, `t_f ≤ T`, certified at every step the loop takes by the errors and step size the pass settled on (`LinPoint.Certifies`) is in the union up to the time reached (`reachAdaptive_outer`, by induction on the fuel as `reachLoop_outer`); Real layer, not float, as `linReach_adaptive`. cora-issue — the algebraic linearization error has the wrong sign here as in the fixed-step pass (see the `linReach` row) ([`NonlinDASys.linErrorCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinErrorCora.lean)). Details below. |
| `simulate` | — | — | R-CTSIM: calls `ode15s` |
| `steadyState` | float | [`NonlinDASys.steadyState`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/SteadyState.lean), [`NonlinDASys.steadyState_spec`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/SteadyStateSpec.lean), [`newtonIterate`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/NewtonIterate.lean), [`newtonIterate_spec`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonIterateSpec.lean) · float: [`NonlinDASys.FloatModel.steadyStateFloat`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/SteadyStateFloat.lean), [`NonlinDASys.FloatModel.Encloses.steadyStateFloat_root`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/SteadyStateFloatRoot.lean), [`NonlinDASys.FloatModel.step_stackRes`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/SteadyStateFloat.lean), [`NonlinDASys.FloatModel.step_stackJac`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/SteadyStateFloat.lean), [`NonlinDASys.newtonTestFloat_sound`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonTestFloatSound.lean) | route a — CORA's loop in floats on the stacked state through a `FloatModel`: `k`, `l`, `A, C, D, F` the centers of the model's enclosures at the point, `M = [A C; D F]`, `delta_z` from an untrusted approximate inverse, the `‖Δz‖₂ < tol` test, `fuel`; the end point is returned only if `newtonTestFloat` passes for `(f, g)` on the stacked box of radius `tol` (`step_stackRes`, `step_stackJac`). Stronger than the real side: a returned `(x', y')` lies within `tol` (sup norm, each block) of exactly one `(x, y)` with `f = 0` and `g = 0` at `u₀`. Real side: as `consistentInitialState` on the stacked state `(x, y)` with the blocks `A, C, D, F` as parameters: the returned `(x', y') = (x + Δx, y + Δy)` has stacked step of 2-norm below `tol` and, where the block matrix is invertible, solves `A Δx + C Δy = -f`, `D Δx + F Δy = -g`; a Newton step, not a steady state (`f = g = 0` is not claimed) |

## Details

**`consistentInitialState` — float layer.** route a — CORA's loop in floats on a `FloatModel`
(interval extensions of `f`, `g` and slope enclosures of the blocks `A, C, D, F`): `l` and `F` the
centers of the model's enclosures at the point, `delta_y` from an untrusted approximate inverse
(`Zonotope.basisInverse`), the same `‖Δy‖₂ < tol` test, `fuel`. The end point is returned only if
`newtonTestFloat` (Krawczyk's test in magnitude form, outward rounding) passes on the box of radius
`tol` about it, `none` otherwise. Stronger than the real side: a returned `y'` lies within `tol`
(sup norm) of exactly one `y` with `g(x₀, y, u₀) = 0` (`existsUnique_zero_of_newtonTest`, via
Brouwer), where the real theorem claims only the stopping test.

**`steadyState` — a candidate of any origin.** [`NonlinDASys.newtonTestTrees`](../../../src/CORALean/ContDynamics/NonlinDASys/Operations/NewtonTestTrees.lean)
is the same test for a system given by its trees, at any candidate and radius
([`newtonTestTrees_root`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonTestTreesRoot.lean)). CORA.cpp's loop may
call it on its result.

**`initReach` — the outer statement.** Outer: a run starting in a start set is in the sets of one
returned entry over the step, provided the linearization `lin` gives every set holding its start
certifies it (`LinPoint.Certifies`: the hypotheses of `linReach_outer`). The split decision
(`perfInd > 1`, `priv_select`) and the linearization (`priv_linearize` at the set's center,
`consistentInitialState` for `y*`) are arguments: heuristics with no guarantee attached.

**`initReach` — cora-issue, the missing argument.** CORA's `@nonlinDASys/initReach.m:66` calls
`linReach(nlnsysDA,Rinit{k},Rinit_y{k},params,options)` with five arguments, but `linReach.m:1`
declares a sixth, `iter` (also `private/priv_select.m:47,54`). `iter` is first used at
`linReach.m:138`, `if perfInd > 1 && iter == 1`, with nothing before it reading it, so MATLAB raises
`Unrecognized function or variable 'iter'` on every step whose `perfInd > 1`, which needs a finite
`options.maxError_x` or `maxError_y` (with the defaults `perfInd` is `0`). The split branch of
`initReach` (l. 71-92) and its recursion is therefore unreachable: the run aborts at the first step
that would split (read from the source, not run). An error is outside the model. The Lean
`NonlinDASys.initReach` takes the split decision as an argument.

**`initReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`linReach` — cora-issue, the sign of the algebraic error.** CORA's
`@nonlinDASys/private/priv_linError_mixed_noInt.m` adds the algebraic linearization error into the
dynamics' as `error_mid = error_x_mid + CF_inv*error_y_mid` (and alike in `priv_linError.m`,
`priv_linError_thirdOrder.m`, `priv_abstractionError_adaptive.m` and, compositionally,
`priv_linError_mixed_noInt_comp.m`, which also takes the local `Csub*pinv(Fsub)` of each subsystem,
see [Althoff 2014, TPS](../../2014/althoff-tps-power-systems.md)), but the linearized DAE has
`ẋ = w + Ã Δx + B̃ Δu + ℓᵈ - C F⁻¹ ℓᵃ` ([Althoff, Krogh 2014, Eqs. 13-15, Cor.
1](../../2014/althoff-tac-nonlinear-dae.md)), and CORA's own algebraic set
`R_y = p.y + (-F_inv)*(f0_con + D*R + E*U + error_y)` has the minus. On the symmetric radius part
the sign is immaterial. On the midpoint part it is not: for `ẋ = y`, `0 = y - x²` linearized at `0`
over `x ∈ [-1, 1]` the error at `x = 1` is `1`, and CORA's set is `[-1, 0]` (read from the source,
not run). Formalized as Cor. 1 (`NonlinDASys.linError`) with its outer theorem, and as the code
computes it (`NonlinDASys.linErrorCora`) with a counterexample theorem. The set reaches `reach`'s
default `'lin'` result: `initReach` / `post` → `linReach` adds
`particularSolution_timeVarying(Verror)` to `Rtp` and `Rti`.

**`linReach` — cora-issue, the sign of the algebraic error, continued.** For `ẋ = y`, `0 = y - u²`,
`x(0) = 0`, `u ∈ [-1, 1]` (linearized at `0`, where CORA does) CORA's step
(`NonlinDASys.linReachCora`) gives the time-point set `Δt [-1, 0]`, and the run under `u ≡ 1` ends
at `Δt`, which the corrected `linReach` holds (`NonlinDASys.linReachCora_misses_counterexample`;
read from the source, not run).

**`linReach` — the witness for the sign.** And the miss reaches the reachable set: `reach` →
`initReach` (line 66) / `post` (line 34) → `linReach` adds `particularSolution_timeVarying(Verror)`
of that set to `Rtp` and `Rti` (`tensorOrder` 2 and 3), so `reach` with the default `'lin'` can miss
reachable states. Witness: `linReachCora`, the step as printed at `linErrorCora`, and
`linReachCora_misses_counterexample`: for `ẋ = y`, `0 = y - u²`, `x(0) = 0`, `u ∈ [-1, 1]` the run
under `u ≡ 1` ends at `Δt`, outside CORA's time-point set `Δt [-1, 0]` and inside the corrected
`linReach`'s (`linReach_outer`), at every `Δt > 0` and Taylor order.

**`linReach` — the real statement, continued.** The error sets are arguments with `linError` (Cor.
1, sign corrected; `linError_outer`) the one to use, its certificate composed by hand, not formally
(Hessian intervals over `R^z`, one Lagrange point per row). The confinement to `R^z` is a
hypothesis, where CORA's `while` loop checks the error after the fact on a set computed under it.
`Verror` joins `oneStep`'s time-varying input instead of a separate
`particularSolution_timeVarying(Verror)`. Side conditions `u* ∈ U`, `0 ∈ Verror`, `F⁻¹ F = I`. Real
layer (`noncomputable`: `oneStep` at the real matrix exponential), not float: the float step
`LinearSys.oneStepFloat` exists (`linearSys` row `oneStep`), but the error sets (`Verror`) and the
linearization are arguments here, which CORA computes itself: the float layer above is
another algorithm, not this definition's twin.

**`linReach` — float layer.** route b — another algorithm than CORA's, `linReachLoopFloat`: on a
solution `g = 0`, so `ẋ = f - M g`, and with `y = y* - S (x - x*) + w` this is an ordinary system in
`x` with the inputs `(w, u)`, stepped by `NonlinearSys`'s float step. `w` is bounded by Krawczyk's
operator (`algBoundFloat`) over the states found, and a guess of it is accepted once the bound lies
strictly inside. The matrices `M`, `N`, `S` and the point are free, so no inverse is certified.

**`linReach` — what the float theorem says.** `linReachLoopFloat_outer`: every given solution that
starts in the start set, its algebraic variables in the start relation and continuous in time, is in
the sets over the step and at its end. That a solution exists is not claimed; that it stays on the
branch of `g = 0` it starts on is proven.

**`linReach` — cora-issue, the compositional error.** CORA's `linReach.m` calls
`priv_linError_mixed_noInt_comp.m` (ll. 96-98) when `options` has the field `index`. For each
subsystem it reads `Csub`, `Fsub` from `options.subsystemJacobian{iSys}` (l. 150) and forms
`CFsub_inv = Csub*pinv(Fsub)` (ll. 151-152), the algebraic error of that subsystem's own constraint
rows only (`error_y`, ll. 126-135), and adds `index{iSys}.X'*error{iSys}` (l. 171). The error of the
dynamics is `ℓᵈ - C F⁻¹ ℓᵃ` with the `F⁻¹` of the full system ([Althoff, Krogh 2014, Cor.
1](../../2014/althoff-tac-nonlinear-dae.md)). Where the constraints couple the subsystems `F` is not
block diagonal, and the local `Csub*pinv(Fsub)` is not the block of `C F⁻¹`, so another subsystem's
constraint error never reaches this subsystem's state (while `Rtotal_y`, l. 182, uses the global
`F_inv`). This is apart from the sign of `CFsub_inv` ([`nonlinDASys`
`linReach_adaptive`](nonlinDASys.md)): for `ẋ₁ = y₁`, `0 = y₁ - y₂`, `ẋ₂ = y₂`, `0 = y₂ - x₂²` with
subsystems `(x₁, y₁)` (input `y₂`) and `(x₂, y₂)` linearized at `0`, subsystem 1 is linear, its
Hessians are `0` and its error set `{0}` for every `Csub`, `Fsub`, while the true error of `ẋ₁` at
`x₂ = 1`, `y = (1, 1)` is `1` (read from the source, not run).

**`linReach` — cora-issue, the compositional error, continued.** Formalized: the per-subsystem step
as printed (`NonlinDASys.compLocalErrorCora`) with a counterexample theorem. The formula-level
version is `NonlinDASys.compositional_local_error_counterexample`. The miss reaches the reachable
set. `NonlinDASys.linReachCompCora` is `linReach.m`'s step as printed on this branch. For the same
system with `x(0) ∈ {0} × [-1, 1]` (linearized at `0`, `p.x = p.y = 0`) the solution from `(0, -1)`
has `x₁(Δt) = 1 - 1/(1+Δt) > 0` while `x₁` of CORA's time-point set is `0`, at every `Δt > 0`,
Taylor order, `pinv(F)`, reduction order, `Csub`, `Fsub` of either sign (so not the sign issue) and
accepting pass's `R_xyu` (`NonlinDASys.linReachCompCora_misses_counterexample`). The error loop
accepts: `maxError` defaults to `Inf`, `error_x = 0` gives `0/0 = NaN`, and the second pass's
`error_y₂ = (1 + 1.1 Δt)²` is within `1.1` times the first's `1` for `Δt ≤ 0.044`. `options.index`
only draws a redundancy warning from `validateOptions` (read from the source, not run).

**`linReach` — cora-issue, the compositional error, continued.**
([`NonlinDASys.compLocalErrorCora_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/CompLocalErrorCora.lean),
[`NonlinDASys.linReachCompCora_misses_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/LinReachCompCora.lean),
[`NonlinDASys.compositional_local_error_counterexample`](../../../src/CORALean/ContDynamics/NonlinDASys/Counterexamples/CompositionalLocalError.lean)).

**`linReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`linReach_adaptive` — formalized with the corrected sign.** Formalized with the corrected sign, as
the fixed-step pass is: `abstractionErrorAdaptive` (`tensorOrder == 2`) returns
`Z_error = Z_error_x - CF_inv Z_error_y` via `linError`, `abstractionErrorAdaptive_outer` holds
every Hessian in the intervals.

**`linReach_adaptive` — the loop.** `step_errorLoopAdaptive` is the `while` loop growing the
admissible error by `expFactor` until the abstraction error fits, [Althoff & Krogh 2014, Alg. 1]
lines 4-10 with CORA's guess for line 5 and `L ⊆ L̄` tested as `errorInt ≤ error_adm` (CORA's
`perfInd <= 1`, without its division, which in Lean would accept any error where the admissible one
is `0`). `step_passAdaptive` halves the step where it does not. `linReachAdaptive` is the two runs of
a step, the first at the finite horizon, the second at the step `T.tune` chose.

**`linReach_adaptive` — heuristics and departures.** The heuristics are arguments with no guarantee
(`AdaptTuning`: `priv_linearize`, the Hessian intervals, `aux_optimaldeltat`, the `varphi`
controller, `expFactor`, the comparison of reals in `errorInt ≤ error_adm`). `fuel` replaces the
unbounded loops and the error loop's divergence test. The confinement is a hypothesis, where CORA
checks the error after the fact. Departures: linear part (`initReach_adaptive`) and error part
(`errorSolution_adaptive`) are one `oneStep` at `U_lin ⊕ Verror` as in `linReach`. The tensor order
is fixed at 2 (no `aux_*TensorOrder*`, `tensorOrder == 3` branch not formalized). The extra pass of
`timeStepequalHorizon` is not modelled.

**`linReach_adaptive` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`outputSet` — float layer.** route a — float: `outputSetLinearFloat` is `outputSetLinear` at
float, one `let` per `let`. `h(p)` is the box of an `OutputFloatModel` (interval extensions of `h`
and of its three Jacobian blocks, the float `h` having no code to run, as `NonlinearSys.FloatModel`
for `f`) at the point boxes of the centers, converted to a zonotope. Each block's box is applied to
its shifted set (`R - p_x`, `R_y - p_y`, `U - p_u`) by `Zonotope.mtimesIntervalMat`, every product
and sum outward-rounded. `outputSetLinearFloat_outer`: for an affine `h` the output of every state,
algebraic variable and input of the float sets lies in the result, under the model's enclosure
(`OutputFloatModel.Encloses`, a user-supplied hypothesis).

**`outputSet` — cora-issue account.** CORA's `@nonlinDASys/outputSet.m` (`aux_outputSet`) expands
the output `h(x, y, u)` about `p = [p_x; p_y; p_u]` with `firstorder = J * (R + (-p_x))` and
`J = nlnsysDA.out_jacobian(p_x,p_y,p_u)`, but for a system with algebraic variables
`@contDynamics/derivatives.m` writes `out_jacobian` as `{Jout.x, Jout.u}` only, so `J` is `∂h/∂x`:
there is no term in `y - p_y` or `u - p_u`, though `R_y` and `U` are sets (the second and third
order terms do cover them, through the Hessian over `[x; y; u]`). For `h(x,y,u) = y`, which
`out_isLinear` marks linear, the output set is the single point `p_y`, the center of `R_y`, and
`y ≠ p_y` is missed. The shipped test outputs depend on `x` alone. Read from the source.

**`outputSet` — formalized, in detail.** Formalized as CORA computes it, `outputSetLinearCora`, with
the counterexample `outputSetLinearCora_counterexample`, and as it should be, `outputSetLinear` with
a term in each of `R`, `R_y` and `U` and `outputSetLinear_outer`: for an affine `h`, the output of
every `x ∈ R`, `y ∈ R_y`, `u ∈ U` lies in it (outer, over the product: `y` is determined by `x` and
`u`, so the true set can be smaller).

**`outputSet` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): with the output y and y in [0.5, 1.5] the output set is the point 1. With the output y2³, y2 in [-1, 1], one state, two algebraic variables and one input, tensorOrderOutput = 2 gives [-3, 3] and tensorOrderOutput = 3 gives [0, 0] (confirmed).

**`reach_adaptive` — the loop.** The `while` loop until `tFinal - t <= tol` (`1e-12`): each step
starts from the time-point set of the last, at the finite horizon the controller gave capped by the
time left (`lastStep` when it exceeds it), with the admissible errors of the pass just run. The
time-interval sets are collected in a union and returned with the time reached.

**`reach_adaptive` — what the tuning cannot affect.** The tuning cannot affect it, since the
certificate is asked of whatever step the pass chose, and a step that is not positive or overshoots
`t_f` ends the loop with `none`.

**`reach_adaptive` — not modelled.** Not modelled: `consistentInitialState` for `Rstart_y` (the
linearization's `y*` is `T.taylor`'s), the order reduction (`reduce`, which only enlarges),
`aux_checkForAbortion`, the algebraic and time-point lists.


**`reach_adaptive` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`outputSet` — cora-issue, third order.** The third-order remainder of `aux_outputSet` sums `j = 1:n+m` (l. 151), while the variables are the `n` states, the `p` algebraic variables and the `m` inputs. The terms of the last `p - n - m` variables, or else of the inputs, are lost. No Lean witness, third order is not formalized.

**`consistentInitialState`, `steadyState` — CORA.cpp's checked solution.** The point is returned only if exactly one solution is proved near it:
[`NonlinDASys.newtonTestTrees_root`](../../../src/CORALean/ContDynamics/NonlinDASys/Theorems/NewtonTestTreesRoot.lean).
