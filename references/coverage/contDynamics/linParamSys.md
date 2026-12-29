# contDynamics/@linParamSys

CORA methods of `contDynamics/@linParamSys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `LinParamSys`, `LinParamSysDT`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `display` | out-of-scope | n/a — plotting/display |  |
| `errorSolution` | float | [`LinParamSys.inputSolutionZono`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolutionZono.lean), [`LinParamSys.inputSolutionZono_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputSolutionZonoOuter.lean) · float: [`LinParamSys.inputSolutionZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolutionZonoFloat.lean), [`LinParamSys.inputReach_subset_inputSolutionZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputReachSubsetInputSolutionZonoFloat.lean), [`LinParamSys.inputSeriesConstFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSeriesConstFloat.lean), [`LinParamSys.mem_inputSeriesConstFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/MemInputSeriesConstFloat.lean) | outer; CORA's body is the input solution over one step at a matrix zonotope: `V r` plus the zonotope-kept orders plus the interval orders plus `E r` times the box `[-1,1]` scaled by the supremum of the absolute value of `V` (a superset of `V`, so no tighter than the Lean remainder over `V`), then `compact_` of zero generators. The Lean `inputSolutionZono` keeps orders 0 and 1 as zonotopes (CORA keeps `length(power.zono)` of them, a field) and takes the remainder over `V` itself; the theorem is that the exact input solution at every member lies in it, not that the two sets are equal |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `getfcn` | out-of-scope | n/a — matlab-runtime |  |
| `initReach` | float | [`LinParamSys.timeInterval`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/TimeInterval.lean), [`LinParamSys.timeInterval_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/TimeIntervalOuter.lean), [`LinParamSys.IsCanonicalTrajectory.timeInterval_outer_varying`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryTimeIntervalOuterVarying.lean), [`LinParamSys.IsCanonicalTrajectory.timePoint_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryTimePointOuter.lean), [`LinParamSys.IsCanonicalTrajectory.timeInterval_outer_varying_inputSolution`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryTimeIntervalOuterVaryingInputSolution.lean), [`LinParamSys.timeIntervalZono`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/TimeIntervalZono.lean), [`LinParamSys.IsCanonicalConstTrajectory.timeIntervalZono_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsConstTrajectoryTimeIntervalZonoOuter.lean) · float: [`LinParamSys.IsCanonicalTrajectory.timeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryTimeIntervalFloatOuter.lean), [`LinParamSys.timeIntervalFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/TimeIntervalFloat.lean), [`LinParamSys.timeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/TimeIntervalFloatOuter.lean), [`LinParamSys.IsCanonicalConstTrajectory.timeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsConstTrajectoryTimeIntervalFloatOuter.lean), [`LinParamSys.timeIntervalZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/TimeIntervalZonoFloat.lean), [`LinParamSys.timeIntervalZonoFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/TimeIntervalZonoFloatOuter.lean), [`LinParamSys.inputSeriesFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSeriesFloat.lean), [`LinParamSys.mem_inputSeriesFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/MemInputSeriesFloat.lean), [`LinParamSys.inputSeriesOneParamFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSeriesOneParamFloat.lean), [`LinParamSys.reachConstFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachConstFloat.lean), [`LinParamSys.reachConstFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachConstFloatOuter.lean) | `priv_inputSolution` and `priv_tie` are `inputSeriesFloat` and `tieFloat`, outer from any powers that hold the products of `r A`; `stepSeriesFloat` proves those of any `constParam` series. The step is sound at `'varParam'` too (`IsTrajectory`, a fresh member at every instant), through a Peano–Baker expansion, at both layers, with an input (at the real layer each order's image of `U` must be closed and convex); at a `matZonotope`, `'constParam'` only, a `'varParam'` run being held by the step of the zonotope's box. cora-issue — CORA's `@linParamSys/private/priv_inputSolution.m` puts the constant offset `c` into the time-varying input set, which holds the time-interval solution only for `0 ∈ V`, so the first time-interval set can miss the start ([`LinParamSys.firstTimeIntervalCora`](../../../src/CORALean/ContDynamics/LinParamSys/Counterexamples/InitReachConstantOffsetCora.lean), [`LinParamSys.firstTimeIntervalCora_counterexample`](../../../src/CORALean/ContDynamics/LinParamSys/Counterexamples/InitReachConstantOffsetCora.lean)). Details below. |
| `initReach_inputDependence` | float | [`LinParamSys.initReachInputDependence`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InitReachInputDependence.lean), [`LinParamSys.dependentHomSol`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/DependentHomSol.lean), [`LinParamSys.dependentLowOrder`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/DependentLowOrder.lean), [`MatExp.inputIntervalTaylorTail`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/InputIntervalTaylorTail.lean), [`LinParamSys.initReachInputDependence_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InitReachInputDependenceOuter.lean), [`LinParamSys.IsConstTrajectory.initReachInputDependence_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsConstTrajectoryInitReachInputDependenceOuter.lean), [`LinParamSys.dependentHomSol_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/DependentHomSolOuter.lean), [`LinParamSys.mem_dependentLowOrder`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/MemDependentLowOrder.lean), [`MatExp.inputTail_mem_inputIntervalTaylorTail`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/InputIntervalTaylorTail.lean), [`LinParamSys.dependentHomSolLowOrder`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/DependentHomSolLowOrder.lean), [`LinParamSys.dependentHomSolLowOrder_counterexample`](../../../src/CORALean/ContDynamics/LinParamSys/Counterexamples/DependentHomSolLowOrder.lean) · float: [`LinParamSys.initReachInputDependenceFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InitReachInputDependenceFloat.lean), [`LinParamSys.initReachInputDependenceFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InitReachInputDependenceFloatOuter.lean) | Formalized as CORA computes `R_lowOrder` (`LinParamSys.dependentHomSolLowOrder`) with that counterexample against any remainder below `r²/2`, and corrected: `LinParamSys.dependentLowOrder` keeps every monomial in `p` of the time orders up to `A²`, `LinParamSys.initReachInputDependence` takes `inputF*Uconst`, and `LinParamSys.initReachInputDependence_outer` proves both sets enclose the solution. cora-issue — CORA's `@linParamSys/private/priv_dependentHomSol.m` drops products of the matrix and input parameters of second order in `p`, and the time-interval correction `inputCorr` uses the center of `Uconst` only. With one parameter and `taylorTerms > intermediateTerms`, `priv_highOrderMappingMatrix.m` (l. 54) indexes a non-cell with braces and fails (run in MATLAB). Details below. |
| `linParamSys` | float | [`LinParamSys`](../../../src/CORALean/ContDynamics/LinParamSys/LinParamSys.lean), [`LinParamSys.IsTrajectory.canonical`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryCanonical.lean), [`LinParamSys.IsConstTrajectory.canonical`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsConstTrajectoryCanonical.lean), [`LinearSys.IsCanonicalTrajectory.toLinParam`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryToLinParam.lean), [`LinearSys.toLinParam`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ToLinParam.lean), [`LinParamSys.inputSet`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSet.lean), [`LinParamSys.mem_inputSet`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryMemInputSet.lean), [`LinParamSysDT`](../../../src/CORALean/ContDynamics/LinParamSysDT/LinParamSysDT.lean), [`LinParamSysDT.IsTrajectory.canonical`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/IsTrajectoryCanonical.lean) | route b — the structure `LinParamSys 𝕄 n` carries CORA's `ẋ = A x + B u + c`. `A` and `B` are in matrix sets of one family, as the constructor accepts a numeric matrix, an `intervalMatrix` or a `matZonotope` for either, a numeric one being the point set and a mix read in the coarser family. `c` is a real vector, and the discrete-time twin `LinParamSysDT` has the same parameters. Its reachability is stated for the canonical form `ẋ = A x + u'` to which `IsTrajectory.canonical` and `IsConstTrajectory.canonical` take every run. `inputSet` is CORA's `V = B*U + c` of `priv_inputSolution` (matrix set times set, plus `c`), which `reachUnion` forms itself from `params.U` in input coordinates and splits at its center (so `c` joins the constant part, and `0 ∈ U` is not asked), and `mem_inputSet` shows every `B u + c` of a run lies in it. Details below. |
| `post` | float | [`LinParamSys.reachStepk`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachStepk.lean), [`LinParamSys.step_reachStepkInput`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachUnion.lean), [`LinParamSys.reachStepk_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachStepkOuter.lean) · float: [`LinParamSys.reachStepkFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachStepkFloat.lean), [`LinParamSys.reachStepkFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachStepkFloatOuter.lean), [`LinParamSys.step_reachStepkFloatInput`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachFloatInput.lean), [`LinParamSys.reachFloatInput_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachFloatInputOuter.lean), [`LinParamSys.inputReach_subset_particularSolutionFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputReachSubsetParticularSolutionFloat.lean), [`LinParamSys.reachZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachZonoFloat.lean), [`LinParamSys.reachZonoFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachZonoFloatOuter.lean), [`LinParamSys.reachZonoVaryingFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachZonoVaryingFloat.lean), [`LinParamSys.reachZonoVaryingFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachZonoVaryingFloatOuter.lean), [`LinParamSys.reachConstFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachConstFloat.lean), [`LinParamSys.reachConstFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachConstFloatOuter.lean) | route a — `reachZonoFloat` is CORA's `initReach` and `post` at a matrix zonotope of one generator, `'constParam'`; `reachZonoVaryingFloat` is for `'varParam'` (Details). Below: one window, outer, in two forms: the homogeneous window as `LinParamSys.reachStepkFloat` (`reachStepkFloat_outer`), and the window with the input `B U ⊕ c` of the state space split into a constant and a recentered part, as `step_reachStepkInput` and, an entry of `reachFloatInput`'s list, `step_reachStepkFloatInput` (`reachFloatInput_outer`). The float run takes the offset as a float vector `c`, related to `sys.c` through `toRealVec`, as `LinearSys` stores its `c` in `𝕋`. The float theorem is about the whole list, every constant-parameter run lying in the window of its time, so a window is enclosed as part of the run it belongs to |
| `postReach` | float | [`LinParamSysDT.reach`](../../../src/CORALean/ContDynamics/LinParamSysDT/Operations/Reach.lean), [`LinParamSys.reachUnion`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachUnion.lean), [`LinParamSysDT.reach_one_outer`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/ReachOneOuter.lean), [`LinParamSysDT.reach_outer`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/ReachOuter.lean), [`LinParamSysDT.reach_outer_on`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/ReachOuterOn.lean), [`LinParamSys.reachUnion_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachUnionOuter.lean) · float: [`LinParamSys.reachFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachFloat.lean), [`LinParamSys.reachFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachFloatOuter.lean), [`LinParamSys.reachFloatInput`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachFloatInput.lean), [`LinParamSys.reachFloatInput_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachFloatInputOuter.lean) | route a — outer: `reachUnion` takes CORA's `params.U` in input coordinates, forms `V = B U ⊕ c` itself and splits it at its center, so `U` need not hold the origin, and `reachUnion_outer` encloses every constant-parameter run (`IsConstTrajectory`, `A` and `B` from their sets) at every time of the horizon. It runs in floats as `reachFloatInput` (`reachFloatInput_outer`, the offset given as a float vector `c` with `toRealVec c = sys.c`); the homogeneous windows (`U = {0}`, `c = 0`) run in floats as `LinParamSys.reachFloat` (`reachFloat_outer`, order by `reachOrderFloat`); each encloses every constant-parameter run at every time of its window |
| `preReach` | float | [`LinParamSys.inputSolution`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolution.lean), [`LinParamSys.expEnclosure`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ExpEnclosure.lean), [`LinParamSys.IsCanonicalConstTrajectory.inputSolution_timeInterval_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsConstTrajectoryInputSolutionTimeIntervalOuter.lean), [`LinParamSys.IsCanonicalConstTrajectory.inputSolution_timeInterval_outer_split`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ConstTrajectoryInputSolutionTimeIntervalOuterSplit.lean), [`LinParamSys.inputSolution_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputSolutionOuter.lean), [`LinParamSys.exp_mem_expEnclosure`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ExpMemExpEnclosure.lean), [`LinParamSys.inputSolutionZono`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolutionZono.lean), [`LinParamSys.inputSolutionZono_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputSolutionZonoOuter.lean) · float: [`LinParamSys.expIntervalFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ExpIntervalFloat.lean), [`LinParamSys.inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolutionFloat.lean), [`LinParamSys.exp_mem_expIntervalFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ExpMemExpIntervalFloat.lean), [`LinParamSys.inputReach_subset_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputReachSubsetInputSolutionFloat.lean), [`LinParamSys.inputSolutionZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/InputSolutionZonoFloat.lean), [`LinParamSys.inputReach_subset_inputSolutionZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputReachSubsetInputSolutionZonoFloat.lean) | cora-issue — CORA's `@linParamSys/preReach.m` (l. 30) calls `priv_mappingMatrix(obj,options)` without `params`, so every call fails. No Lean witness, a call error (run in MATLAB, see Details) |
| `simulate` | out-of-scope | n/a — random/sampling | draws `randPoint(obj.A)` and integrates with `ode45`; cora-issue — CORA's `@linParamSys/simulate.m` sets `tFinal = params.tFinal/size(params.u,2)` (l. 67) without `- params.tStart` (as `@nonlinParamSys/simulate.m`, l. 65, has it) and uses it only with `timeStep`; without, `tSpan = [tStart, params.tFinal]` (l. 76) for each of the `k` input segments, shifted by `t(end)` (l. 120), so the last time is `k·tFinal`: for two input columns, `tStart = 0`, `tFinal = 1` it is `2`. A wrong trajectory, not a reachable-set soundness issue. ([`LinParamSys.simulateEndTimeCora_exceeds`](../../../src/CORALean/ContDynamics/LinParamSys/Counterexamples/SimulateEndTimeCora.lean)); |

## Details

**`initReach` — cora-issue account.** CORA's `@linParamSys/private/priv_inputSolution.m` (l. 32)
puts the constant offset `c` of the constructor (added "10-September-2025") into the input set
`V = B*params.U + c`, which it treats as a time-varying input: `inputSet = V*r + ...` is added to
the hull of the whole step, `Rtotal = Rhom + Rinput` (`initReach.m` l. 50-58), and that holds the
time-interval solution only for `0 ∈ V` (then `V*s ⊂ V*r`). The constant-input correction
`inputCorr = inputF*zonotope(vTrans)` covers `vTrans = B*uTrans` only, not `c`, and
`aux_set_originContained` of `postProcessing.m` gives `originContained = ~any(sys.c)` for `B = 0`
and, for another `B`, evaluates `c` only `if isa(sys,'linearSys')`, so `linParamSys` with `0 ∈ U`
reports the origin contained. For `A = intervalMatrix(-1, 0.01)`, `B = 0`, `c = 1`, `R0 = {0}`,
`U = {0}`, `uTrans = 0`, `timeStep = r`: `V = {1}`, `vTrans = 0`, `Rtrans = 0`, `inputCorr = 0`,
`Rhom = enclose({0},{0}) = {0}`, so the first time-interval set is the neighbourhood (the Taylor and
interval-matrix widths, of order `r^2` times `0.01`) of the point `1 - e^{-r}`, and the state
`x(0) = 0` is outside.

**`initReach` — cora-issue account, continued.** `post` adds `Rinput` to the previous interval set
(the branch without `uTransVec`), so the later steps inherit the error. The time-point set is
correct. Unsound. Formalized for a certain `a` in `ℝ` (`LinParamSys.firstTimeIntervalCora`, the
point `c*(e^{a r} - 1)/a` widened by `w`), with a counterexample theorem for `a = -1`, `c = 1`,
every `w` below `1 - e^{-r}` (read from the source, not run).

**`initReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`post` — varying parameters.** `LinParamSys.reachZonoVaryingFloat` is `initReach` and `post` at a
matrix zonotope of any number of generators whose parameters change at any time, with the inputs. The
sets at the step ends are proved as well as those over the steps, here and in `reachZonoFloat`. The
terms of the Peano–Baker series of the state are in the orders of `MatExp.expMatZonoEnclosure`
([`MatExp.exists_mem_expMatZonoEnclosure_of_remainder`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExistsMemExpMatZonoEnclosureOfRemainder.lean)),
those of the input in `inputSolutionZonoFloat`
([`LinParamSys.peanoBakerInput_mem_inputSolutionZonoFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/PeanoBakerInputMemInputSolutionZonoFloat.lean)).

**`initReach`, `post` — one constant parameter.** `LinParamSys.reachZonoFloat` keeps the powers of the
system matrix by the powers of its one parameter, for the exponential and for the correction of the first
window, which holds every member's flow ([`LinParamSys.timeIntervalOneParamFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/TimeIntervalOneParamFloatOuter.lean),
[`LinParamSys.timeIntervalOneParamFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/TimeIntervalOneParamFloat.lean),
[`MatExp.oneParamPowerBoxes`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/OneParamPowerBoxesFloat.lean),
[`MatExp.pow_mem_oneParamPowerBoxes`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/PowMemOneParamPowerBoxesFloat.lean)).

**`initReach`, `post` — several constant parameters.** `LinParamSys.reachConstFloat` runs CORA's steps for
any number of parameters, from the series
[`LinParamSys.stepSeriesFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/StepSeriesFloat.lean)
([`LinParamSys.stepSeriesFloat_encloses`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/StepSeriesFloatEncloses.lean)). Its second order keeps the products of two
parameters, from [`MatExp.dependentTermsZonoFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/DependentTermsZonoFloat.lean)
([`MatExp.dependentTermsZonoFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/DependentTermsZonoFloatOuter.lean)).
The correction of the first window is `tieFloat` ([`LinParamSys.mem_tieFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/MemTieFloat.lean)), that of the box of the matrices with
an input [`LinParamSys.IsCanonicalTrajectory.timeIntervalFloat_outer_inputSolution`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/TrajectoryTimeIntervalFloatOuterInputSolution.lean). The end of a step is `endFloat`, the states over it `overFloat` and the input's part `inputFloat`
([`LinParamSys.StepSeries.Encloses.endFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/EndFloatOuter.lean),
[`LinParamSys.StepSeries.Encloses.overFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/OverFloatOuter.lean),
[`LinParamSys.StepSeries.Encloses.inputFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/InputFloatOuter.lean)).

**`initReach_inputDependence` — float layer.** `LinParamSys.initReachInputDependenceFloat` takes the
states with a one appended, so that `A(p)` and `u(p)` are one matrix set with one parameter vector
([`LinParamSys.StepSeries.Encloses.extendedStep_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ExtendedStepOuter.lean)). The center of the inputs
joins `u`, since the set over the step holds the start only where the rest holds the origin.

**`initReach`, `post` — balanced states.** Where states scaled by powers of two admit the step at a lower
Taylor order, the run takes those. The system, its sets and its runs change together
([`MatExp.scaleConj_mem_scaleConjMatZono`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ScaleConjMatZonoFloatMem.lean),
[`Zonotope.divRows_outer`](../../../src/CORALean/ContSet/Zonotope/Float/Theorems/DivRowsOuter.lean),
[`LinParamSys.reachZonoBalancedFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachZonoBalancedFloat.lean),
[`LinParamSys.reachZonoBalancedFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachZonoBalancedFloatOuter.lean)).
The brake benchmark needs it: its norm falls from about 1100 to below one.

**`post` — for all times.** [`LinParamSys.reachZonoUnboundedFloat`](../../../src/CORALean/ContDynamics/LinParamSys/Operations/ReachZonoUnboundedFloat.lean)
answers for an unbounded horizon by a second run from a box that holds the initial set and to which the
set after `K` steps returns: the last `K` windows of it hold every later state
([`LinParamSys.reachZonoUnboundedFloat_outer`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/ReachZonoUnboundedFloatOuter.lean), by
[`LinParamSys.IsTrajectory.shift`](../../../src/CORALean/ContDynamics/LinParamSys/Theorems/IsTrajectoryShift.lean)). CORA's script of the platoon
benchmark compares projections to pairs of coordinates instead, which proves no containment.

**`initReach_inputDependence` — cora-issue account.** CORA's
`@linParamSys/private/priv_dependentHomSol.m`, which `initReach_inputDependence` (and through it
`@contDynamics/linReach.m` for a `nonlinParamSys` with interval parameters) uses, expands the
one-step solution of `ẋ = A x + u`, `A = A_c + Σᵢ pᵢ A_g⁽ⁱ⁾`, `u = U_c + Σᵢ pᵢ U_G⁽ⁱ⁾` (one
parameter vector for both), to second order in `p` in `R_lowOrder`, and leaves the time orders from
`A³` (state) and `A³ r⁴` (input) to the high-order mapping matrices. Of the input's
`(r I + A r²/2 + A² r³/6) u` it misses the products `A_g⁽ⁱ⁾ U_G⁽ʲ⁾ r²/2` (all `i`, `j`), half of the
mixed `(A_c A_g⁽ʲ⁾ + A_g⁽ʲ⁾ A_c) U_G⁽ⁱ⁾ r³/6`, the cubic `A_g⁽ⁱ⁾ A_g⁽ʲ⁾ U_G⁽ᵏ⁾ r³/6`, and writes
`A_g⁽ⁱ⁾ r³/6 U_c` for `(A_g⁽ⁱ⁾)² r³/6 U_c`. For `A = p₁ [0 1; 0 0]`, `u = p₁ e₂`, a second parameter
with zero generators, `x(0) = 0`, the run at `p₁ = 1` is `x(r) = (r²/2, r)`, every point of
`R_lowOrder` has first coordinate `0`, and CORA's other terms there bound it by `E r = O(r^(η+2))`,
so `Rfirst.tp` misses `x(r)` (read from the source).

**`initReach_inputDependence` — cora-issue account, continued.** The time-interval set has a second
gap: `Rhom = enclose(Rinit, Rhom_tp) + F*Rinit + inputCorr` with
`inputCorr = inputF*B*zonotope(uTrans + center(Uconst))` corrects the input's curvature over the
step at the center of `Uconst` only, while `Rhom_tp` integrates all of it: for `A = [0 -1; 1 0]`
(zero generator), `u = p₁ e₁`, `Rinit = {0}`, `params.U = {0}`, the run
`x(t) = p₁ (sin t, 1 - cos t)` is at `t = r/2` about `r²/8` off the segment
`{λ p₁ (sin r, 1 - cos r)}` that `Rtotal` is up to `O(r⁴)` (read from the source, not run).

**`initReach_inputDependence` — the corrected expansion.** Formalized with the expansion corrected:
`dependentLowOrder` keeps every monomial of the time orders up to `A²` in `p` (the squares
half-center, half-generator as CORA does, the `pᵢpⱼ` pairs and the `pᵢpⱼpₗ` input products as
generators, the dependency between monomials dropped, as CORA's zonotope does), and
`initReachInputDependence` takes `inputF*Uconst` for CORA's `inputF*center(Uconst)`. The theorem:
for every shared `p ∈ [-1,1]ᵏ`, `x₀ ∈ Rinit` and `t ∈ [0, r]` under CORA's `‖A r‖/(η+2) < 1` at the
box, `x(r)` is in the time-point set and `x(t)` in the time-interval set (and so for every
`'constParam'` run with that input). The constant input is given in input coordinates and carried to
the state space as `B Uconst ⊕ c`, `B` ranging over all of `sys.B` (CORA's `inputCorr` is
`inputF*sys.B*zonotope(...)`). `B_c Uconst ⊕ c` keeps the parameters of `sys.A` in its generators
(which a matrix zonotope's own generators in the product would not) and goes through
`dependentHomSol`. The deviation `(B - B_c) Uconst` is an input independent of them, carried by
`inputSolutionZono` as `sys.RV` is.

**`initReach_inputDependence` — differences from CORA.** CORA's `priv_dependentHomSol` takes
`Uconst` as the state-space input without `B` (its only caller, `nonlinParamSys.linearize`, has
`B = 1`), so the deviation has no counterpart there, and the run's `B` is any member of `sys.B`.
Differences: orders `3 … η` and `R_hom_state`'s exponential over the box `sys.A.interval` (CORA's
`intermediateTerms = 2`; above it CORA keeps matrix zonotopes, tighter). The further time-varying
input `params.U` (`sys.RV`), `uTrans` and the final `reduce` are not modelled.

**`initReach_inputDependence` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): a nonlinParamSys x' = p(x+1), p in [-1, 1], from 0, one step of 0.5, gives [-0.503, 0.503], while p = 1 ends at e^0.5 - 1 = 0.6487. With taylorTerms = 8 and intermediateTerms = 4 it errors: Brace indexing is not supported for variables of this type (`priv_highOrderMappingMatrix`, l. 54) (confirmed).

**`linParamSys` — the generic instance.** It is generic over the matrix-set representation `𝕄` (the
float interval matrix instantiates it), `LinearSys.toLinParam` over `Scalar 𝕋`, both computable, and
the theorem is stated for them: every `LinearSys` canonical trajectory is a constant-parameter
canonical trajectory of its parametric image, `B` (as the point set) and `c` carried over.

**`simulate` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): simulate(linParamSys(intervalMatrix(-1,0.1),1),params) with tStart=0, tFinal=1 and u=[1 1] returns last time 2 (confirmed).

**`preReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): preReach(sys,options) errors: Not enough input arguments (confirmed).
