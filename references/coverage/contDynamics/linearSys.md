# contDynamics/@linearSys

CORA methods of `contDynamics/@linearSys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `LinearSys`, `MatExp`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `affineSolution` | float | [`LinearSys.constInputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ConstInputSolution.lean), [`LinearSys.stepInputConst`](../../../src/CORALean/ContDynamics/LinearSys/Operations/StepInputConst.lean), [`LinearSys.expIntegral_mem_constInputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemConstInputSolution.lean) · float: [`LinearSys.inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InputSolutionFloat.lean), [`LinearSys.expIntegral_mem_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemInputSolutionFloat.lean), [`LinearSys.inputReach_subset_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachSubsetInputSolutionFloat.lean), [`LinearSys.affineSolutionNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AffineSolutionNear.lean), [`LinearSys.affineSolutionNear_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/AffineSolutionNearOuter.lean) | float: outer; route a: the constant input (and offset) is one of the inputs of the set `V` that `inputSolutionFloat` encloses over a step, so the integrated exponential at it lies in the float enclosure |
| `canonicalForm` | float | [`LinearSys.canonicalForm`](../../../src/CORALean/ContDynamics/LinearSys/Operations/CanonicalForm.lean), [`LinearSys.canonicalForm_state_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CanonicalFormOuterState.lean), [`LinearSys.canonicalForm_output_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CanonicalFormOuterOutput.lean) · float: [`LinearSys.canonicalFormFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/CanonicalFormFloat.lean), [`LinearSys.canonicalFormFloat_state_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CanonicalFormFloatStateOuter.lean), [`LinearSys.canonicalFormFloat_output_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CanonicalFormFloatOutputOuter.lean), [`LinearSys.inputSetFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InputSetFloat.lean), [`LinearSys.inputSetFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputSetFloatOuter.lean) | Real side: outer, real layer (`noncomputable`: real vector arithmetic and `Recenter`). The system carries CORA's full equation and the returned system is `(A, I, 0, C, 0, 0, 0, I)` as in CORA; `u' = B(uVec + u) + c + E w` lies in `U_ + u_` and `v' = D(uVec + u) + k + F(vVec + v)` in `V_ + v_`, `V_ = D U + F(V − centerV)`, for one piece of the piecewise constant `uVec`, `vVec` at a time (the extra zero column CORA adds for the output times repeats the formula at `uVec = 0`). Exactness is not claimed: the set operations are outer. Details below. |
| `display` | out-of-scope | n/a — plotting/display |  |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `errorSolution_adaptive` | float | [`LinearSys.errorSolutionAdaptive`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ErrorSolutionAdaptive.lean), [`LinearSys.errorSolutionOrder`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ErrorSolutionOrder.lean), [`LinearSys.expIntegral_mem_errorSolutionAdaptive`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemErrorSolutionAdaptive.lean), [`LinearSys.expIntegral_mem_errorSolutionAdaptive_static`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemErrorSolutionAdaptiveStatic.lean) · float: [`LinearSys.errorSolutionAdaptiveFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ErrorSolutionAdaptiveFloat.lean), [`LinearSys.errorSolutionOrderFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ErrorSolutionOrderFloat.lean), [`LinearSys.expIntegral_mem_errorSolutionAdaptiveFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemErrorSolutionAdaptiveFloat.lean), [`LinearSys.expIntegral_mem_errorSolutionAdaptiveFloat_static`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemErrorSolutionAdaptiveFloatStatic.lean) | route a — outer, at both layers; the real one is `noncomputable` (the matrix exponential of `\|A\|Δt`), the float one (`errorSolutionAdaptiveFloat`, `errorSolutionOrderFloat`) rounds outward and is sound at any order it picks. `Rerror = ⊕ᵢ₌₀^η Aⁱ Δt^{i+1}/(i+1)! Vdyn ⊕ E Δt Vdyn (⊕ eAtInt Vstat)` with `E = [-W, W]`, `W = \|e^{\|A\|Δt} − ∑ᵢ₌₀^η \|A\|ⁱΔtⁱ/i!\|` entrywise, and the theorems say it holds `∫₀^Δt e^{Aσ}dσ (v + s)` for inputs held at one point `v ∈ Vdyn`, `s ∈ Vstat`, at every order `η`; the time-varying input (an integral over a signal) is not proved for this remainder. Not an alias of `LinearSys.inputSolution`, whose remainder is a norm series. The order loop (`errorSolutionOrder`, gain of the dominant edge, from `η = 2`) takes the comparison `lt` and a fuel, as CORA's `while true` has no bound; `options.tt_err` is the parameter `η` |
| `falsify` | out-of-scope | n/a — solver-dependent | optimisation and wall-clock search for a falsifying trajectory. cora-issue — CORA's `global/functions/helper/dynamics/falsify/falsifyKoopman.m` (l. 292) sets `cobs(1:n) = 1` for a point initial set, so the returned initial state lies outside it. A nominal input `params.u` with more pieces than the grid reads `parmas.u` and fails (`@linearSys/falsify.m` l. 413, `falsifyKoopman.m` l. 410, `falsifyMonteCarlo.m` l. 64). `@linearSys/falsify.m` (l. 87) also checks the default algorithm instead of the given one; the helper still refuses an unknown name, but lists only its own two. No Lean witness, falsification depends on solvers (run in MATLAB, see Details) |
| `full` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `generateRandom` | out-of-scope | n/a — random/sampling |  |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `getfcn` | out-of-scope | n/a — matlab-runtime |  |
| `homogeneousSolution` | float | [`LinearSys.timePointStep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePointStep.lean), [`LinearSys.timeInterval`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimeInterval.lean), [`LinearSys.timePoint`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePoint.lean), [`LinearSys.timePointStep_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepOuter.lean), [`LinearSys.timePointStep_subset_reach_add_error`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepSubsetAddError.lean), [`LinearSys.timePointStep_subset_constInput_add_error`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepSubsetConstInputAddError.lean), [`LinearSys.timeInterval_outer_at`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalOuterAt.lean) · float: [`LinearSys.timePointStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePointStepFloat.lean), [`LinearSys.timePointStepFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepFloatOuter.lean), [`LinearSys.homogeneousSolutionNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/HomogeneousSolutionNear.lean), [`LinearSys.homogeneousSolutionNear_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/HomogeneousSolutionNearOuter.lean) |  |
| `identify` | proved | [`LinearSys.identify`](../../../src/CORALean/ContDynamics/LinearSys/Operations/Identify.lean), [`LinearSys.identifyCandidate`](../../../src/CORALean/ContDynamics/LinearSys/Operations/IdentifyCandidate.lean), [`LinearSys.identifyCandidate_fit`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IdentifyCandidateFit.lean), [`LinearSys.identify_le_candidate`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IdentifyLeCandidate.lean), [`dmdCandidate_leastSquares`](../../../src/CORALean/Global/DmdCandidateLeastSquares.lean), [`LinearSys.ofABc`](../../../src/CORALean/ContDynamics/LinearSys/Operations/OfABc.lean) | partial: algorithm `dmd` only, real layer (`noncomputable`), not float. Returns the system, `linearSys(A, B, c)` with CORA's defaults for the other matrices (`LinearSys.ofABc`), as `priv_identifyDMD` does. The SVD `X1 = V S Wᵀ` of the regressors `[x; 1; u]` is an argument (a factorization, not computed), and so is `computeError` (`err`, compared by `lt`); the data points come as `dx`, whose interpolation to a uniform step and finite differences (`uniformTimeStepSize`, `getDataPoints`) are not modelled. `'opt'` (`fmincon`) is not formalized. Details below. |
| `initReach` | float | [`LinearSys.reach`](../../../src/CORALean/ContDynamics/LinearSys/Operations/Reach.lean), [`LinearSys.WithInput.reachStepk`](../../../src/CORALean/ContDynamics/LinearSys/Operations/WithInputReachStepk.lean), [`LinearSys.WithInputSplit.reachStepk`](../../../src/CORALean/ContDynamics/LinearSys/Operations/WithInputSplitReachStepk.lean), [`LinearSys.timeInterval_timePoint_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalTimePointOuter.lean), [`LinearSys.reachStepkWrappingFree_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachStepkWrappingFreeOuter.lean) · float: [`LinearSys.reachStepkWrappingFreeFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachStepkWrappingFreeFloat.lean), [`LinearSys.reachStepkWrappingFreeFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachStepkWrappingFreeFloatOuter.lean), [`LinearSys.initReachNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InitReachNear.lean), [`LinearSys.IsCanonicalTrajectory.reachRunNear_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsTrajectoryReachRunNearOuter.lean), [`LinearSys.start_not_mem_add_inputReach`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/InputSetOffCenterCora.lean) |  |
| `initReach_adaptive` | float | [`LinearSys.adaptTimeStep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AdaptTimeStep.lean), [`LinearSys.autoStep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AutoStep.lean), [`LinearSys.autoRun`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AutoRun.lean), [`LinearSys.tunedRun_error_le`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TunedRunErrorBudget.lean), [`LinearSys.manualRun_H_exact`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ManualRunHExact.lean), [`LinearSys.manualRun_t_eq`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ManualRunTEq.lean) · float: [`LinearSys.adaptTimeStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AdaptTimeStepFloat.lean), [`LinearSys.adaptiveStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/AdaptiveStepFloat.lean), [`LinearSys.adaptiveStepFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/AdaptiveStepFloatOuter.lean), [`LinearSys.polyWindowFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/PolyWindowFloat.lean) | route a — [1, Alg. 2] in floats: `adaptTimeStepFloat` computes the step size and truncation order of one step, `adaptiveStepFloat` runs it and `adaptiveStepFloat_outer` says its window holds every run over the step; CORA's tuning of the very first step is the first call of that loop.; from a polynomial zonotope (poly-adaptive): `polyWindowFloat`, CORA.cpp's order at nearest |
| `isCanonicalForm` | float | [`LinearSys.IsCanonicalForm`](../../../src/CORALean/ContDynamics/LinearSys/Definitions/IsCanonicalForm.lean), [`LinearSys.isCanonicalForm_canonical`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsCanonicalFormCanonical.lean), [`LinearSys.canonicalForm_C_ne_one`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CanonicalFormCNeOne.lean) · float: [`LinearSys.isCanonicalFormFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/IsCanonicalFormFloat.lean), [`LinearSys.isCanonicalFormFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsCanonicalFormFloatSound.lean) | Prop-valued predicate on the system, at the real values of its entries, without the `C` clause; the theorem says the system `canonicalForm` returns satisfies it. cora-issue — CORA's `@linearSys/isCanonicalForm.m` also demands `C == eye(nrOfOutputs)`, which `canonicalForm`'s own output violates for `C = 2` and which is a size error for a non-square `C`; Formalized without the `C` clause (`B = I`, `m = n`, noises = outputs, `c = k = E = D = 0`); the counterexample theorem shows the returned system is in canonical form and its `C` is not `I`. Details below. |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `linearSys` | float | [`LinearSys`](../../../src/CORALean/ContDynamics/LinearSys/LinearSys.lean), [`LinearSys.IsTrajectory.canonical`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsTrajectoryCanonical.lean), [`LinearSys.IsCanonicalTrajectory.isTrajectory_canonical`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsCanonicalTrajectoryIsTrajectoryCanonical.lean), [`LinearSys.closedForm_flow`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ClosedFormFlow.lean), [`LinearSys.eq_closedForm_of_flow`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/EqClosedFormOfFlow.lean) | route b — the structure `LinearSys 𝕋 n` carries CORA's full equation, `ẋ = A x + B u + c + E w`, `y = C x + D u + k + F v` (the dimensions `m`, `q`, `r`, `s` as fields), is generic over `Scalar 𝕋` and computable. The reachability algorithms and the closed form are stated for the canonical form `ẋ = A x + u'` (`LinearSys.IsCanonicalTrajectory`), to which `LinearSys.IsTrajectory.canonical` takes every run of the full equation, as CORA's `reach` runs on `canonicalForm` (the real-layer `closedForm`, noncomputable, is the formula the theorems are about and is not linked), and both theorems are stated for it. The closed form solves the ODE and is the only solution |
| `linearSysDT` | float | [`LinearSys.discretize`](../../../src/CORALean/ContDynamics/LinearSys/Operations/Discretize.lean), [`LinearSys.discretizeEnclosure`](../../../src/CORALean/ContDynamics/LinearSys/Operations/DiscretizeEnclosure.lean), [`LinearSys.discretizeMatZonotope`](../../../src/CORALean/ContDynamics/LinearSys/Operations/DiscretizeMatZonotope.lean), [`LinearSys.discretize_reachSetExact_subset_add_reachInputError`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeReachSetExactSubsetAddReachInputError.lean), [`LinearSys.discretize_reachSetExact_subset_inputReach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeReachSetExactSubsetInputReach.lean), [`LinearSys.IsCanonicalTrajectory.discretizeEnclosure_mem_reach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeEnclosureReach.lean), [`LinearSys.IsCanonicalTrajectory.discretizeMatZonotope_mem_reach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeMatZonotopeReach.lean) · float: [`LinearSys.discretizeEnclosureFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/DiscretizeEnclosureFloat.lean), [`LinearSys.discretizeMatZonotopeFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/DiscretizeMatZonotopeFloat.lean), [`LinearSys.IsCanonicalTrajectory.discretizeEnclosureFloat_mem_reach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeEnclosureFloatReach.lean), [`LinearSys.IsCanonicalTrajectory.discretizeMatZonotopeFloat_mem_reach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DiscretizeMatZonotopeFloatReach.lean) |  |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `nonlinearSys` | float | [`LinearSys.isCanonicalTrajectory_iff_nonlinearSys`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/IsCanonicalTrajectoryIffNonlinearSys.lean) · float: [`LinearSys.nonlinearSysFloatModel`](../../../src/CORALean/ContDynamics/LinearSys/Operations/NonlinearSysFloatModel.lean), [`LinearSys.nonlinearSysFloatModel_encloses`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/NonlinearSysFloatModelEncloses.lean), [`LinearSys.eval_nonlinearSysDynExpr`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/EvalNonlinearSysDynExpr.lean) | route a — float: the converted system `ẋ = A x + u` as a `NonlinearSys.FloatModel` (`nonlinearSysFloatModel`: `A X ⊕ U` in directed rounding, the Jacobian blocks `A` and the identity exact), which `NonlinearSys.FloatModel.reachFloat` runs; `nonlinearSysFloatModel_encloses` ties it to the real converted system. Real side: the theorem that the trajectories of the two agree |
| `oneStep` | float | [`LinearSys.oneStep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/OneStep.lean), [`LinearSys.IsCanonicalTrajectory.oneStep_timePoint_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepTimePointOuter.lean), [`LinearSys.IsCanonicalTrajectory.oneStep_timeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepTimeIntervalOuter.lean), [`LinearSys.IsCanonicalTrajectory.sub_mem_inputReach_shift`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsTrajectorySubMemInputReachShift.lean) · float: [`LinearSys.oneStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/OneStepFloat.lean), [`LinearSys.IsCanonicalTrajectory.oneStepFloat_timePoint_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepFloatTimePointOuter.lean), [`LinearSys.IsCanonicalTrajectory.oneStepFloat_timeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepFloatTimeIntervalOuter.lean), [`MatExp.constCorrectionMatrix_subset_intervalConstCorrectionMatrix`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ConstCorrectionMatrixSubsetFloat.lean) | Real side: outer, real layer (`noncomputable`: the matrix exponential). One block (CORA's default `blocks`; `decompose` and `block_operation` are the identity); returns `(Rtp, Rti)`, the other outputs are the `let`s. `Pu` is `inputSolution` at the singleton `{u}`, which is CORA's series for a constant input; `C_input` is `G u` with `MatExp.constCorrectionMatrix`, `C_state` is `F X`. `linComb` where CORA says `enclose` (convex hull). Both theorems take the same side conditions as `inputReach_subset_inputSolution` at `U` and at `{u}`; the time-interval one needs `0 ∈ U`, which CORA's `U` (a centered input set) satisfies but its code does not check. Details below. |
| `outputSet` | float | [`OutputEq.outputSetNoise`](../../../src/CORALean/ContDynamics/OutputEq/Operations/OutputSetNoise.lean), [`OutputEq.outputSetNoise_outer`](../../../src/CORALean/ContDynamics/OutputEq/Theorems/OutputSetNoiseOuter.lean), [`OutputEq.outputSet`](../../../src/CORALean/ContDynamics/OutputEq/Operations/OutputSet.lean), [`OutputEq.outputSet_outer`](../../../src/CORALean/ContDynamics/OutputEq/Theorems/OutputSetOuter.lean) | route b — generic over `Scalar 𝕋` and the set operation classes, computable; outer: `C R + D U + k + F V` encloses the output at every state, input and noise value. `U` is passed already shifted by `uTrans`; the `Y = R` shortcut for an empty `C` and the `reduce` to `saveOrder` are not modelled |
| `particularSolution_constant` | float | [`LinearSys.constInputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ConstInputSolution.lean), [`LinearSys.stepInputConst`](../../../src/CORALean/ContDynamics/LinearSys/Operations/StepInputConst.lean), [`LinearSys.expIntegral_mem_constInputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemConstInputSolution.lean) · float: [`LinearSys.inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InputSolutionFloat.lean), [`LinearSys.expIntegral_mem_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMemInputSolutionFloat.lean), [`LinearSys.inputReach_subset_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachSubsetInputSolutionFloat.lean), [`LinearSys.particularConstantNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ParticularConstantNear.lean), [`LinearSys.particularConstantNear_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ParticularConstantNearOuter.lean) | float: outer; route a: the constant input (and offset) is one of the inputs of the set `V` that `inputSolutionFloat` encloses over a step, so the integrated exponential at it lies in the float enclosure |
| `particularSolution_timeVarying` | float | [`LinearSys.inputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InputSolution.lean), [`LinearSys.particularSolution`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ParticularSolution.lean), [`LinearSys.stepInput`](../../../src/CORALean/ContDynamics/LinearSys/Operations/StepInput.lean), [`LinearSys.inputSolution_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputSolutionOuter.lean), [`LinearSys.inputSolution_subset_constInput_add_errorBox`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputSolutionSubsetConstInputAddErrorBox.lean), [`LinearSys.IsCanonicalTrajectory.inputSolution_timeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputSolutionTimeIntervalOuter.lean), [`LinearSys.IsCanonicalTrajectory.inputSolution_timeInterval_outer_split`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputSolutionTimeIntervalOuterSplit.lean) · float: [`LinearSys.inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/InputSolutionFloat.lean), [`LinearSys.inputReach_subset_inputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachSubsetInputSolutionFloat.lean), [`LinearSys.particularTimeVaryingNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ParticularTimeVaryingNear.lean), [`LinearSys.inputReach_subset_particularTimeVaryingNear`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachSubsetParticularTimeVaryingNear.lean) |  |
| `post` | float | [`LinearSys.timeInterval`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimeInterval.lean), [`LinearSys.timePointStep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePointStep.lean), [`LinearSys.timeInterval_outer_at`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalOuterAt.lean), [`LinearSys.timeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalOuter.lean), [`LinearSys.timeInterval_outer_setLinComb`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalOuterSetLinComb.lean), [`LinearSys.timeInterval_subset_reach_add_error`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalSubsetAddError.lean) · float: [`LinearSys.timeIntervalFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimeIntervalFloat.lean), [`LinearSys.timeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimeIntervalFloatOuter.lean), [`LinearSys.timePointStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePointStepFloat.lean), [`LinearSys.timePointStepFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepFloatOuter.lean), [`LinearSys.postNear`](../../../src/CORALean/ContDynamics/LinearSys/Operations/PostNear.lean), [`LinearSys.IsCanonicalTrajectory.reachRunNear_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsTrajectoryReachRunNearOuter.lean), [`LinearSys.wrappingFree_misses_flow`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/WrappingFreeConstantPartCora.lean) | cora-issue — with `wrapping-free`, CORA's `@linearSys/post.m` maps the rest of the constant input's solution in no later step, so the sets lose the flow ([`LinearSys.wrappingFree_misses_flow`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/WrappingFreeConstantPartCora.lean)). Details below. |
| `reach` | float | [`LinearSys.reach`](../../../src/CORALean/ContDynamics/LinearSys/Operations/Reach.lean), [`LinearSys.WithInput.reach`](../../../src/CORALean/ContDynamics/LinearSys/Operations/WithInputReach.lean), [`LinearSys.WithInputSplit.reach`](../../../src/CORALean/ContDynamics/LinearSys/Operations/WithInputSplitReach.lean), [`LinearSys.reachKrylovFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachKrylovFloat.lean), [`LinearSys.IsCanonicalTrajectory.reach_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachOuter.lean), [`LinearSys.IsCanonicalTrajectory.reach_outer_convexCompact`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachOuterConvexCompact.lean), [`LinearSys.IsCanonicalTrajectory.reach_outer_horizon`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachOuterHorizon.lean), [`LinearSys.IsCanonicalTrajectory.reach_outer_horizon_inputSolution`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachOuterHorizonInputSolution.lean) · float: [`LinearSys.reachFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachFloat.lean), [`LinearSys.reachWrappingFreeFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachWrappingFreeFloat.lean), [`LinearSys.reachFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachFloatOuter.lean), [`LinearSys.reachFloat_timePoint_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachFloatTimePointOuter.lean), [`LinearSys.reachWrappingFreeFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachWrappingFreeFloatOuter.lean), [`LinearSys.reachFloatInput`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachFloatInput.lean), [`LinearSys.reachWrappingFreeFloatInput`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachWrappingFreeFloatInput.lean), [`LinearSys.reachFloatInput_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachFloatInputOuter.lean), [`LinearSys.reachWrappingFreeFloatInput_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachWrappingFreeFloatInputOuter.lean), [`LinearSys.reachBoxFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachBoxFloat.lean), [`LinearSys.reachBoxFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachBoxFloatOuter.lean), [`LinearSys.reachAdaptiveFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachAdaptiveFloat.lean), [`LinearSys.reachAdaptiveFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachAdaptiveFloatOuter.lean), [`LinearSys.reachKrylovSoundFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachKrylovSoundFloatOuter.lean) | cora-issue — CORA's `@linearSys/reach.m` is unsound in six ways. The Krylov mode trusts an unchecked error bound and drops the constant input, the disturbance and the feedthrough. `fromStart` never accumulates the constant input. `standard` and `wrappingfree` do not map the curvature box of the constant input. `decomp` adds the output offset twice. `adaptive` reads the output offset from the wrong column ([`Krylov.jawecki_bound_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Counterexamples/JaweckiBoundCora.lean), [`Krylov.reach_krylov_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Counterexamples/ReachKrylov.lean)). Details below. |
| `reachBackward` | float | [`LinearSys.maxBackReachTimeInterval`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MaxBackReachTimeInterval.lean), [`LinearSys.minBackReachTimeInterval`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MinBackReachTimeInterval.lean), [`LinearSys.backReachSetExistsForallExact`](../../../src/CORALean/ContDynamics/LinearSys/Definitions/BackReachSetExistsForallExact.lean), [`LinearSys.maxBackReachTimeInterval_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MaxBackReachTimeIntervalInner.lean), [`LinearSys.minBackReachTimeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MinBackReachTimeIntervalOuter.lean), [`LinearSys.backReachSetExistsForallExact_eq`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/BackReachSetExistsForallExactEq.lean), [`LinearSys.backReachSetForallExistsExact_eq`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/BackReachSetForallExistsExactEq.lean) · float: [`LinearSys.minBackReachRunFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MinBackReachRunFloat.lean), [`LinearSys.minBackReachTimeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MinBackReachTimeIntervalFloatOuter.lean), [`LinearSys.maxBackReachRunFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MaxBackReachRunFloat.lean), [`LinearSys.maxBackReachStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MaxBackReachStepFloat.lean), [`LinearSys.maxBackReachInitFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MaxBackReachInitFloat.lean), [`LinearSys.maxBackReachCZFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/MaxBackReachCZFloat.lean), [`LinearSys.maxBackReachRunFloat_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MaxBackReachRunFloatInner.lean), [`LinearSys.maxBackReachStepFloat_encloses`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MaxBackReachStepFloatEncloses.lean), [`LinearSys.maxBackReachInitFloat_encloses`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MaxBackReachInitFloatEncloses.lean), [`LinearSys.maxBackReachCZFloat_subset`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MaxBackReachCZFloatSubset.lean), [`LinearSys.backReachPointFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/BackReachPointFloatOuter.lean), [`LinearSys.backReachRowsFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/BackReachRowsFloatSound.lean), [`LinearSys.backReachRowsFloat_empty`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/BackReachRowsFloatEmpty.lean) | minimal side at the end time from outside (CORA's default): `backReachPointFloat`, over a certified box; rows without a point prove it empty. Maximal side from the inside: the float run's `R̂^{∃∀}` is inside the exact run's, with `Z̲_U` an outer float set recorded with its excess and the margin paid in line 10's widening of `Ẑ_W`. Hypotheses are on the inputs only (float `U`, `W₀`, polytopes and `Zw` holding the exact ones); the float input solution holding the exact one, and one order throughout, are proved or checked |
| `reachInner` | float | [`LinearSys.reachInner`](../../../src/CORALean/ContDynamics/LinearSys/Definitions/ReachInner.lean), [`LinearSys.reachInnerRep`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachInnerRep.lean), [`LinearSys.timePointStepInner`](../../../src/CORALean/ContDynamics/LinearSys/Definitions/StepInner.lean), [`LinearSys.reachInner_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachInnerInner.lean), [`LinearSys.reachInnerRep_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachInnerRepInner.lean), [`LinearSys.timePointStepInner_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepInnerInner.lean), [`LinearSys.timePointStepInner_subset_reachSetExact`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepInnerSubsetReachSetExact.lean) · float: [`LinearSys.reachInnerRepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachInnerRepFloat.lean), [`LinearSys.reachInnerRepFloat_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachInnerRepFloatInner.lean), [`LinearSys.timePointStepInnerRepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TimePointStepInnerRepFloat.lean), [`LinearSys.timePointStepInnerRepFloat_inner`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TimePointStepInnerRepFloatInner.lean) | float: inner; the float run (or step) minus `reachErrorFloat` (or `timePointStepInnerErrorFloat`), what it owes against the exact held-input set, by the certified float `minkDiffRep`; `none` where the certificate fails. cora-issue — CORA's `@linearSys/reachInner.m` computes the outputs in `aux_compOutputSet` (l. 77-104) by `f(set{i},V)` with the input `V` of the state equation, B(U + u) + c, where the feedthrough needs the input U + u of the system; and a disturbance set `params.W` is refused by a warning only, so the set is that of the system without it. Neither result is an inner approximation. No Lean witness, the outputs of the inner set are not modelled (run in MATLAB, see Details) |
| `simulate` | — | — | R-CTSIM: calls `ode45` on the flow (`simulate.m` lines 121-132, output `y` and events through the same call); the exact flow is `LinearSys.closedForm` and `LinearSys.closedForm_flow` says it solves the ODE, but a row for `simulate` would claim more than the integrator computes |
| `sparse` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `taylorMatrices` | float | [`MatExp.expRemainderMat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Definitions/ExpRemainderMat.lean), [`MatExp.expRemainderInterval`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Definitions/ExpRemainderMat.lean), [`MatExp.expRemainder`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpRemainder.lean), [`MatExp.expRemainderOrder_le`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpRemainderOrderLe.lean), [`MatExp.expRemainderOrder_spec`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpRemainderOrderSpec.lean), [`MatExp.expRemainderStep_spec`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpRemainderStepSpec.lean), [`MatExp.abs_correctionMatrix_le`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/AbsCorrectionMatrixLe.lean) · float: [`LinearSys.taylorMatricesFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/TaylorMatricesFloat.lean), [`LinearSys.taylorMatricesFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/TaylorMatricesFloatOuter.lean), [`LinearSys.expRemainderSquaringFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ExpRemainderSquaringFloat.lean), [`MatExp.expRemainderBound`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpRemainderBoundFloat.lean), [`MatExp.expRemainderBound_le`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpRemainderBoundFloat.lean), [`MatExp.expTaylor_mem_expIntervalTaylor`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpIntervalTaylorFloat.lean), [`MatExp.tuneOrder`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/TuneOrderFloat.lean), [`MatExp.tuneStep`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/TuneStepFloat.lean), [`MatExp.tuneOrder_spec`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/TuneOrderSpecFloat.lean), [`MatExp.tuneStep_spec`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/TuneStepSpecFloat.lean), [`MatExp.expRemainderEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpRemainderEntrywiseFloat.lean), [`MatExp.expRemainderMat_le_expRemainderEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpRemainderMatLeEntrywiseFloat.lean), [`MatExp.intervalCorrectionMatrixEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/IntervalCorrectionMatrixEntrywiseFloat.lean), [`MatExp.expDiff_mem_intervalCorrectionMatrixEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/IntervalCorrectionMatrixEntrywiseFloat.lean), [`MatExp.intervalConstCorrectionMatrixEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/IntervalConstCorrectionMatrixEntrywiseFloat.lean), [`MatExp.expIntegralDiff_mem_intervalConstCorrectionMatrixEntrywise`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/IntervalConstCorrectionMatrixEntrywiseFloat.lean) | float: `taylorMatricesFloat` is CORA's algorithm at its order, `e^{\|A\|Δt}` by scaling and squaring where CORA uses `expm`; outer (`F` from order 2) |
| `trajectoryError` | float | [`LinearSys.trajectoryError`](../../../src/CORALean/HybridDynamics/Operations/TrajectoryError.lean), [`LinearSys.trajectoryError_outer`](../../../src/CORALean/HybridDynamics/Theorems/TrajectoryErrorOuter.lean) · float: [`LinearSys.trajectoryErrorFloat`](../../../src/CORALean/HybridDynamics/Operations/TrajectoryErrorFloat.lean), [`LinearSys.trajectoryErrorFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/TrajectoryErrorFloatOuter.lean) | outer, all three outputs in floats, `E_err` over the reals. Against `y = x₀ + (Ax₀ + b)t`, `b` the input at the center time `tc` (`GuardMap.sdcInput`), the solution `x = e^{At}x₀ + Γ(t)u` errs by `x + t f₁ − (y + t f₂)`, `t ∈ [tmin, tmax]`, `0 ≤ tmin`. For `x₀ ∈ R₀` the error lies in `E_err`; along `n` it is `c · x₀ − d` for every `x₀`, with one `c` in `c_tilde` and one `d` in `d_tilde`, which CORA documents as `?`. Details below. |
| `verify` | float | [`LinearSys.verify`](../../../src/CORALean/ContDynamics/LinearSys/Operations/Verify.lean), [`LinearSys.verify_safe`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifySafe.lean), [`LinearSys.verify_violated`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyViolated.lean), [`LinearSys.IsVerifySound`](../../../src/CORALean/ContDynamics/LinearSys/Definitions/IsVerifySound.lean), [`LinearSys.not_holds_unsafeSet_of_verifyConvex_violated`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyConvexUnsafe.lean), [`LinearSys.supportLower`](../../../src/CORALean/ContDynamics/LinearSys/Operations/SupportLower.lean), [`LinearSys.supportLower_mem_image_reachSetExact`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/SupportLowerMemImageReachSetExact.lean), [`LinearSys.supportCounterexample`](../../../src/CORALean/ContDynamics/LinearSys/Operations/SupportCounterexample.lean), [`LinearSys.counterexample_of_verifyHalfspace_violated`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/CounterexampleOfVerifyHalfspaceViolated.lean), [`LinearSys.interpolated_run_mem`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InterpolatedRunMem.lean) · float: [`LinearSys.verifyFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyFloat.lean), [`LinearSys.verifyFloat_safe`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyFloatSafe.lean), [`LinearSys.verifyFloat_violated`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyFloatViolated.lean) | Real side: [1, Alg. 3] with `reachFn`, `innerApprox`, `distG`, `distF`, `le` as parameters; soundness is relative to `IsVerifySound` (`reachFn` outer, `innerApprox` inner, the sign of each distance meaning containment or meeting); `some true` gives the safe and unsafe sets on all reached states, `some false` a violation, `none` claims nothing. cora-issue — CORA's `priv_verifySTL_kochdumper.m` evaluates a predicate by the last unsafe set's code instead of `max(list)`, and `priv_verifyRA_zonotope.m` accepts a touching outer set because `d_Fo = 0 <= 0` ([`LinearSys.verifyRAOuterVerdictCora_touch_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifyRAOuterVerdictCora.lean)); `priv_verifyRA_supportFunc.m` drops a `diag` in its curvature term, reads one column by two linear indices, and drops unverified times shorter than `1e-14` ([`LinearSys.verifyTimeDropCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifyTimeSetdiffCora.lean)). Sound: `LinearSys.verifySupportFuncFloat_sound`. Details below. |

## Details

**`canonicalForm` — float layer.** route a — float: `canonicalFormFloat` returns `U_`, `V_` as float
zonotopes (`recenter` is exact) and the offsets `u_`, `v_` as boxes, every sum and product rounded
outward. `canonicalFormFloat_state_outer` and `canonicalFormFloat_output_outer` say `u'` lies in
`U_ ⊕ u_` and `v'` in `V_ ⊕ v_`.

**`canonicalForm` — the float reaches with inputs.** The float reaches with inputs
(`reachFloatInput`, `reachWrappingFreeFloatInput`, `manualReachFloat`, `reachAdaptiveFloat`) read
`B` and `c` off the system and run on `inputSetFloat`, `B U ⊕ c`, the state part of `canonicalForm`
at `W = {0}`.

**`identify` — guarantees.** Guarantees, both about the data and not the dynamics: if the data obeys
`ẋ = A' x + B' u + c'` for some `(A', B', c')`, the blocks of the full-rank candidate reproduce `dx`
at every point exactly. And the system returned has `err` no larger than any rank's candidate. And
the full-rank candidate `X2 W S⁻¹ Vᵀ` is a least-squares fit of `X2 ≈ M X1` for any data, consistent
or not (`dmdCandidate_leastSquares`). No claim for the rank-reduced candidates, or that a small
`err` means a good model.

**`identify` — the `'dmd'` fit.** The `'dmd'` fit is the stacked-snapshot candidate of [Proctor et
al. 2016](../../2016/proctor-siads-dmd-control.md) (`Eq. 26`, `Eq. 28`: one SVD of the regressors,
the state and input blocks read off), with a constant `1` in the regressor for the offset `c` the
paper does not have. The paper's output SVD and reduced-order model are not part of `identify`. Its
full-rank properties, including `Ā = X' X†` (`dmdCandidate_eq_mul_pinv`), are on that page.

**`isCanonicalForm` — cora-issue account.** CORA's `@linearSys/isCanonicalForm.m` documents
canonical form as `x' = Ax + u`, `y = Cx + v` and `canonicalForm` returns the system
`(A, I, 0, C, 0, 0, 0, I)` with the original `C`, but its code also demands `C == eye(nrOfOutputs)`.
For `C = 2` in `ℝ¹` (`canonicalForm`'s own output) the test is false, and for a non-square `C`
(`n ≠ r`) the comparison of an `r × n` with an `r × r` matrix is a MATLAB size error (read from the
source, not run).

**`isCanonicalForm` — float layer.** Route a: float is a one-sided Boolean test on float
coefficients, each entry compared with `0` or `1` by `le` in both directions. `true` implies the
predicate at the real values the floats denote, `false` claims nothing.

**`isCanonicalForm` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): canonicalForm(linearSys(-1,1,[],2),...) returns a system with C=2 and isCanonicalForm = 0 (confirmed).

**`oneStep` — float layer.** route a — float: `oneStepFloat` mirrors `oneStep` `let` by `let` over
float zonotopes: `[e^{AΔt}]` is `expIntervalFloat`, `PU` and `Pu` are `inputSolutionFloat` at `U`
and at the point zonotope `{u}`, `[F]` and `[G]` are the float `intervalCorrectionMatrix` and
`intervalConstCorrectionMatrix` at the point box of `A` (the real `G` lies in the float one
entrywise, `constCorrectionMatrix_subset_intervalConstCorrectionMatrix`). Both float theorems take
an admissible order (`IsOrderAdmissibleFloat`) instead of the real ones' convexity, closedness and
boundedness hypotheses, which float zonotopes meet, and the time-interval one keeps `0 ∈ U`.

**`post` — cora-issue, the rest of the constant part with `wrapping-free`.** `@linearSys/post.m` maps the
homogeneous set, shifts it by `center(Rtrans)` and adds `interval(Rtrans) - center(Rtrans)` to `Rpar`
once per step, but the rest of an earlier step is mapped by no later one. The rest comes from the
remainder of the series, so it is small for many Taylor terms. For `x' = x + 1`, `x(0) = 0`,
`timeStep = 1/8`, `taylorTerms = 2` the set at `27/8` ends below the state
([`LinearSys.wrappingFree_misses_flow`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/WrappingFreeConstantPartCora.lean)).
CORA.cpp, whose lines are the same, gives `28.22425 < 28.22428`. `LinearSys.postNear` hands the rest
mapped by `e^{AΔt}` to the next step and encloses every trajectory.
MATLAB R2024b, CORA v2026.1.0 (904a444): the time-point set of step 27 is `[28.219898, 28.224247]`, the state `28.224284`; it is
the first step that misses the state, and with `standard` none of 60 does (confirmed).
The step keeps what its state holds
([`LinearSys.isReachStepNear_post`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsReachStepNearPost.lean)),
by the flow one step on ([`LinearSys.affineFlow_add`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/AffineFlowAdd.lean)).

**`initReach` — input sets off the origin.** The set over the first step holds the input solution of
the whole step, which contains the earlier times only if the input set holds `0`
([`LinearSys.start_not_mem_add_inputReach`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/InputSetOffCenterCora.lean)).
`reach` moves the center to the constant input before, a direct call must do so itself. CORA.cpp's `init_reach` and `one_step`
move it ([`Zonotope.moveCenter`](../../../src/CORALean/ContSet/Zonotope/Float/Operations/MoveCenter.lean),
[`Zonotope.moveCenter_outer`](../../../src/CORALean/ContSet/Zonotope/Float/Theorems/MoveCenterOuter.lean)), and hold every trajectory
([`LinearSys.IsCanonicalTrajectory.reachRunInput_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachRunInputOuter.lean),
[`LinearSys.IsCanonicalTrajectory.oneStepMoved_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepMovedOuter.lean),
[`LinearSys.IsCanonicalTrajectory.oneStepClosedFormMoved_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/OneStepClosedFormMovedOuter.lean)).
`LinearSys.reachRunNear` alone refuses such a set by a test of the center
([`Zonotope.zero_mem_of_isCentered`](../../../src/CORALean/ContSet/Zonotope/Float/Theorems/ZeroMemOfIsCentered.lean)).
The first step holds the flow and the input's share
([`LinearSys.isReachStateNear_initReach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/IsReachStateNearInitReach.lean)),
the constant part by one interval matrix
([`LinearSys.expIntegral_mulVec_mem_constantByMatrixNear`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExpIntegralMulVecMemConstantByMatrixNear.lean)).

**`reach` — cora-issue, the Krylov error bound.** CORA's `@linearSys/reach.m` with
`linAlg = 'krylov'` (`priv_initReach_Krylov`) chooses every Krylov order in
`priv_subspace_Krylov_individual_Jawecki` by Err_a `= τ_{m+1,m}γ_m tFinal^m/m!`, Thm. 1 of [Jawecki,
Auzinger and Koch, BIT 2020](../../2020/jawecki-bit-krylov-error-bounds.md), and adds a box of
radius `krylovError` for the Krylov error. Thm. 1 is proved in the nonexpansive case `W(σA) ⊆ ℂ⁻`
only, and nothing checks it: neither for the system matrix (`priv_subspace_Krylov_jaweckiBound`) nor
for the integrator matrix `C̃ = [A u; 0 0]` of an input (`priv_inputSolution_Krylov`,
`priv_krylov_R_uTrans`), whose field of values contains `x*C̃x > 0` at `x = (εu, 1)` for every
`u ≠ 0`. For `A = [0 0; 1 1]`, `u = e₁` the Arnoldi iteration from `e₃` gives `V = [e₃ e₁]`,
`τ₃,₂ = γ₂ = 1`, so Err_a at CORA's first order `2` is `t²/2`, while the error in the second
coordinate is `e^t - 1 - t > t²/2` for every `t > 0`. With `tFinal = timeStep = t` and
`krylovError = t²/2` CORA accepts order `2` and the box around `V e^{tT}e₁` misses the constant
input's solution (read from the source, not run).

**`reach` — cora-issue, the Krylov error bound, continued.** At the user level, `reach` on this `A`
with `B = [1; 0]`, `R0 = {0}`, `U = zonotope(1)`, `tFinal = timeStep = 3`, `krylovError = 9/2`,
`krylovStep = 1`, `zonotopeOrder = 10` reaches the Jawecki test only through `priv_krylov_R_uTrans`
(no other subspace is built), and its first time-point set `Htp + RTrans` lies in
`|x₂| ≤ 2·krylovError = 9` for every `expm` output, while the run from `0` under `u ≡ 1` has
`x₂(3) = e³ - 4 > 16`. Formalized: both counterexample theorems. CORALean's `reach` computes no
Krylov approximation.

**`reach` — the Krylov error bound, repaired.** [`Krylov.error_le_column_residual`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ErrorLeColumnResidual.lean)
(from [`Krylov.error_le_residual`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ErrorLeResidual.lean) and
[`Krylov.error_le_residual_integral`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ErrorLeResidualIntegral.lean))
bounds `‖e^{tA}c - ν V e^{tT}e₁‖₂` by `e^{tμ}(|ν|(|τ|‖w‖|γ|t^k/k! + (Σ_j ε_j)t) + ρ)` for every
`A`: `μ` bounds the quadratic forms of `A` and of `T`, `ε_j` the column norms of the residual of the
Krylov identity `A V = V T + τ w e_k* + Δ`, `ρ` the distance of `ν V e₁` from `c`. It needs no
orthogonality of `V`, and for `μ = 0`, `ε = 0` it is Jawecki's Thm. 3 (the test CORA runs, valid
for `W(A) ⊆ ℂ⁻` only). The float side computes every factor rounded up: `Krylov.quadBoundUp`
(Gershgorin's discs of the symmetric part, [`Krylov.quad_le_quadBoundUp`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/QuadLeQuadBoundUp.lean)),
the residual of the stored basis ([`Krylov.residual_le_residualNormFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ResidualNormFloatBound.lean)),
the start error ([`Krylov.startError_le_startErrorFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/StartErrorFloatBound.lean)),
the decay product by ratios, so that no `k!` is formed ([`Krylov.decayProduct_bound`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/DecayProductFloatBound.lean)),
assembled in [`Krylov.error_le_errorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ErrorBoundFloatOuter.lean).

[`Krylov.subspaceFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/SubspaceFloat.lean)
searches the order with it (Arnoldi: [`Krylov.arnoldiFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/ArnoldiFloat.lean),
upper Hessenberg by [`Krylov.arnoldiFloat_hessenberg`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ArnoldiFloatHessenberg.lean);
its output, as `krylov.arnoldi` returns it, meets the Krylov identity up to the computed start error and residuals,
[`Krylov.arnoldiFloat_relation`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ArnoldiFloatRelation.lean))
and [`Krylov.subspaceFloat_error_le`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/SubspaceFloatSound.lean)
says an accepted order meets the tolerance on all of `[0, t_f]`, whatever `A`.

**`reach` — the Krylov error of earlier windows, in a Lyapunov weight.** The bound above carries the error of
a restarted window with `e^{tμ}`, `μ` Gershgorin's bound of the symmetric part, which for a stable but
non-normal `A` (ARCH26 AFF `RND02`, `RND04`-`RND06`: `μ_A ≈ 551`, eigenvalues in `[-5, -1] ± 0.5i`) is
astronomically above the true decay. [`Krylov.quad_exp_le_weighted`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/QuadExpLeWeighted.lean)
shows `(e^{tA}x)* P (e^{tA}x) ≤ e^{2μt} x* P x` for a symmetric `P` with `x* P A x ≤ μ x* P x`
(`A*P + PA ≼ 2μP`, `μ` negative for a Lyapunov solution), and
[`Krylov.norm_exp_le_weighted`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/NormExpLeWeighted.lean)
turns it into `‖e^{tA}x‖₂ ≤ √(b/a) e^{μt}‖x‖₂` for `a x*x ≤ x* P x ≤ b x*x`.
[`Krylov.restarted_error_le_growth`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/RestartedErrorLeGrowth.lean)
accumulates local errors for exact steps that grow by `g_j` in a gauge, and
[`Krylov.restarted_error_le_weighted`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/RestartedErrorLeWeighted.lean)
applies it to the gauge `√(x* P x)`: with the windows' local 2-norm errors `ε'_j` and
`β_{j+1} ≥ e^{μΔt_j} β_j + √b ε'_j`, the 2-norm error after `N` windows is at most `β_N/√a`, the
condition number paid once. The Krylov window bound itself keeps its 2-norm `μ` (`Δt_j` is short).

The float side, [`Krylov.lyapunovCertificateFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/LyapunovCertificateFloat.lean),
checks a given float `P` and a factor `L` of `P - aI` (a Cholesky factor, from anywhere): the rounded
products `L*L` and `PA` leave `P - aI - L*L` and `PA + (PA)* + I` small in Gershgorin's sense, which
makes `P` symmetric with `x*Px ≥ (a - ρ)x*x`, bounded above by Gershgorin, with a rate. A growth
`σ` makes it the check of `A - σI` with the rate `σ` higher, which covers a matrix that is not
stable: with `σ = 1/T` over a horizon `T`, an undamped oscillator or an integrator grows by a power
of `T` in this bound, where `e^{μ_A T}` overflows
([`Krylov.lyapunovCertificateFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/LyapunovCertificateFloatSound.lean),
[`Krylov.lyapunovCertificateFloat_norm_exp_le`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/LyapunovCertificateFloatNormExpLe.lean)).

[`Krylov.restartedErrorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/RestartedErrorBoundFloat.lean)
rounds the recursion up ([`Krylov.restartedErrorBoundFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/RestartedErrorBoundFloatSound.lean)).
Cost: `O(n³)` once per system for the two products (`PA` in `O(n nnz(A))` for a sparse `A`).

Inside a window the error is bounded at every time, not only at its end:
[`Krylov.restarted_error_le_weighted_inside`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/RestartedErrorLeWeightedInside.lean)
shows that for a local error `ε_N` valid at every time `s ∈ [0, T]` of window `N` and `γ ≥ e^{μs}`,
`‖e^{sA} v^{[N]} - W(s)‖₂ ≤ (γ β_N + √b ε_N)/√a` (`γ = 1` for a nonpositive rate `μ`, no decay
counted). [`Krylov.windowErrorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/WindowErrorBoundFloat.lean) rounds it up
([`Krylov.windowErrorBoundFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/WindowErrorBoundFloatSound.lean), tested by
[`Krylov.windowErrorOkFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/WindowErrorOkFloat.lean), which adds the range of
`e^{μ⁺T}` to the test of the finished windows). The smaller of this and the Gershgorin carry is a bound
([`Krylov.carryMinFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/CarryMinFloatSound.lean)); CORA.cpp's `KrylovWindows` reports it.
The hypothesis is that the local error is within `ε_N` at every time of the window. For a Krylov step it is discharged:
[`Krylov.error_le_errorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/ErrorBoundFloatOuter.lean)
bounds the Krylov error at every `s ∈ [0, t]` by the float `Krylov.errorBoundFloat` of `t` (every factor of the real bound is nondecreasing in `s`), and
[`Krylov.windowErrorBoundFloat_sound_of_errorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/WindowErrorBoundFloatKrylov.lean)
takes only `ε_N = errorBoundFloat(T)`, as CORA.cpp forms it.

[`Krylov.windowsFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Theorems/WindowsFloatOuter.lean)
encloses `e^{tA}c` at every `t = iΔt + s` by `ν V` of window `i` of the `k`-dimensional system
`ẏ = T y` (`LinearSys.reachFloat`, whose curvature `[F]` is applied to the set at the start of each
window) plus a ball of the tolerance. Not formalized: the support-function bookkeeping of
CORA.cpp's `priv_verify_ra_krylov` (the rows `W = ν V* v`, the hull and the integral of the input),
and the input solution `priv_inputSolution_Krylov`.

**`reach` — cora-issue, Krylov curvature at the end of the step.** `aux_propagate_HomSol` in
`priv_reach_krylov.m` forms `c_expMatrix = eAdt * eAtk`, `eAtk = expm(H·time)`, `time = t - Δt`, so
`c_expMatrix = e^{H(t_k+Δt)}`, and then `hom_tie = |c| C V c_expMatrix F(:,1)`, the curvature of
the step `[t_k, t_k+Δt]` read at the state at its end. The interpolation of Lemma III.3 gives
`e^{H(t_k+s)}e₁ = e^{Ht_k}((1-s/Δt) e₁ + (s/Δt) e^{HΔt}e₁ + F e₁)`, the curvature at the state at
its start, `e^{Ht_k} F e₁`; the two differ by the factor `e^{HΔt}`, which is not near `I` when
`‖H‖Δt` is large. Read from the source, not run; whether the interval of `F` is wide enough to
absorb the factor was not decided, so no counterexample is formalized. CORALean's windows apply
`[F]` at the start, as `Alg2Corrected` does.

**`reach` — cora-issue, the Krylov mode drops the inputs.** CORA's `@linearSys/reach.m` (l. 80-81)
with `linAlg = 'krylov'` runs `priv_reach_krylov`, which with `priv_initReach_Krylov`,
`priv_krylov_R_uTrans`, `priv_inputSolution_Krylov` and
`priv_exponential_Krylov_projected_linSysInput` reads of the system only `A`, `B` (`params.U = B*U`,
`uTrans = B*uTrans`, `priv_initReach_Krylov` l. 43-44) and `C` (every set is `C*`, also
`timePoint.set{1} = C*R0`, l. 65). The constant input `c`, the disturbance `E*W`, the feedthrough
`D*u`, the output offset `k` and the noise `F*V` appear in none of these files. The constant input
is solved once (`priv_krylov_R_uTrans`, l. 46) from `uTransVec(:,1)`. The loop's update of
`params.uTrans` (l. 95-97, "input trajectory not yet implemented") reaches nothing, so every later
column is ignored. For `ẋ = 0·x + 1·u + 1` (`linearSys(0,1,1)`), `R0 = {0}`, `U = {0}`, the first
time-point set is `zonotope([0, ε, ε])` (`{0}` at `krylovError ≤ 2 eps`): `R0 = {0}` builds no state
subspace, `U` has no generators, and the Arnoldi pass on `[0 0; 0 0]` breaks down at once, so
`c_new = 0`. The run is at `x(Δt) = Δt`, missed for `krylovError < Δt/2`. Formalized as that path
(`Krylov.reachKrylovCora1D`) with the counterexample on a run. Read from the source, not run.

**`reach` — cora-issue, the Krylov mode drops the inputs, continued.**
([`Krylov.reachKrylovCora1D_constant_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Counterexamples/ReachKrylovCora1D.lean)).
CORALean's `reach` has no Krylov mode.

**`reach` — cora-issue, `fromStart`.** CORA's `@linearSys/private/priv_reach_fromStart.m` adds the
constant-input solutions of the earlier steps inside `if isa(PU,'contSet')` (l. 93-96):
`PU = reduce(PU + Q * PU_0 + P * Pu_0, ...)`. `oneStep` returns
`PU_0 = particularSolution_timeVarying(...)`, which for `representsa_(U,'origin',eps)` is
`block_zeros(blocks)` (l. 48-50), the numeric `zeros(n,1)`, and `canonicalForm` gives
`U_ = B*U + E*W`, the origin for `U = {0}`, `W = {0}`. So the test fails at every step, `P * Pu_0`
(the constant input `uTrans`, `c`, `B*center(U)`, `E*center(W)`) is never added, and the set of step
k is `Q^(k-1) * Hti_0` plus the input of one step only. `priv_reach_decomp.m` accumulates before its
test and is not affected. `'fromStart'` is in `getMembers('linAlg')` and `getMembers('linAlg4HA')`,
so `reach(sys,params,options)` and the hybrid-automaton analysis take it. For `linearSys(0,0,1)`
(`ẋ = 1`), `R0 = {0}`, `U = {0}`, `timeStep = 1`, `tFinal = 3`: `eAdt = 1`, `Pu_0 = 1`, the
time-point sets are `{1}, {1}, {1}` and the time-interval sets `[0,1]` at every step, where the
states are `1, 2, 3` and `Rti{2}` should be `[1,2]`. Unsound.

**`reach` — cora-issue, `fromStart`, continued.** Formalized for `R0 = {0}`, `U = {0}` in `ℝ`
(`LinearSys.fromStartTimePointCora`, against the recursion `LinearSys.constantInputTimePoint`), with
a counterexample theorem: the state after step `k+1` is `k+1`, CORA's set is `{1}` (read from the
source, not run).
([`LinearSys.fromStartTimePointCora`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachFromStartCora.lean),
[`LinearSys.fromStartTimePointCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachFromStartCora.lean)).

**`reach` — cora-issue, the curvature of the constant input.** CORA's `@linearSys/oneStep.m` returns
`Hti = enclose(X,Htp) + C_state` without the curvature `C_input = G*u` of the constant input and
adds it at the end, `Rti = Hti + PU + C_input` (l. 84-88). `priv_reach_standard.m` (the branch
without `uTransVec`) propagates only the hull, `Hti = eAdt * Hti + Pu` (l. 102-103), and adds the
first step's box again, unrotated and unscaled, `Rti = Hti + PU + C_input` (l. 117).
`priv_reach_wrappingfree.m` (l. 115-116, 124) does the same, and `priv_reach_fromStart.m` (l. 99)
and `priv_reach_decomp.m` (l. 107) take `Rti = Hti + PU` and drop it for `k >= 2` (they read the
sixth output `Pu_0` of `oneStep`, not the eighth). The second step is `e^{AΔt}` applied to the
first, curvature included, so the box has to be mapped too (the `uTransVec` branch of `standard` is
not affected: it calls `affineSolution` with a fresh `C_input = G*u(:,k)` per step). In one
dimension a trajectory is monotone, so the hull of the end points covers it and the error does not
show. It needs a rotation or a shear.

**`reach` — cora-issue, the curvature of the constant input, continued.** A python transcription of
the printed lines for `A = [0 1; -1 0]`, `c = (1, 0)`, `R0 = {0}`, `U = {0}`, `timeStep = 1`,
`taylorTerms = 10`, `linAlg = 'standard'`: `G*u = ([-0.00446, 0.06427], [-0.01970, 0.12581])` and
the `x₁` extent of `Rti{2}` is `[0.8370, 0.9736]`, where `x₁(1.5) = sin 1.5 = 0.9975` (and
`x₁(π/2) = 1`) is outside. Unsound. Formalized for a chain of three integrators (`A³ = 0`,
`taylorTerms = 2`, `E = 0`, `G*u = ([-√3/27, 0], [-1/8, 0], {0})`, exactly the first step's
deviation from its chord): `LinearSys.standardRtiCora` (`Rti` of step `k+1`, box unmapped) misses
`x(3/2) = (9/16, 9/8, 3/2)`, the solution `x(t) = (t³/6, t²/2, t)` being checked by
`LinearSys.chain_hasDerivAt`, and so does `Hti` alone, the set of `fromStart`/`decomp` (read from
the source, not run).
([`LinearSys.standardRtiCora`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachCurvatureInputCora.lean),
[`LinearSys.standardRtiCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachCurvatureInputCora.lean),
[`LinearSys.decompRtiCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachCurvatureInputCora.lean)). The
float steps `LinearSys.standardStepsFloat` and `LinearSys.wrappingFreeStepsFloat` have the box in the
first set over a step, which they map.

**`reach` — cora-issue, `decomp`.** CORA's `@linearSys/private/priv_reach_decomp.m` sets
`V = V + v(:,1)` right after `canonicalForm` (l. 49), and every output set is
`priv_outputSet_canonicalForm(linsys,X,V,v,k) = C*X + V + v`, so the output offset
`v = D*uTrans + k + F*(centerV + vVec)` is added twice (`standard` and `fromStart` pass `V` as
`canonicalForm` returns it). For `linearSys('s',-1,1,0,1,0,1)` (`ẋ = -x + u`, `y = x + 1`),
`R0 = {0}`, `U = {0}`, `partition = [1,1]` (`c_partition` accepts it), `linAlg = 'decomp'`,
`tFinal = timeStep`: `x = 0`, the output is `y = 1`, `V_ = 0`, `v_ = k = 1`, and the output set is
`0 + (0 + 1) + 1 = {2}`. Every time-point and time-interval set is shifted by `v`. Unsound. Also in
the loop (l. 99-104):
`decompose(reduce(recompose(PU, options.reductionTechnique, options.zonotopeOrder),blocks))` hands
`recompose` three arguments (`@contSet/recompose.m` takes one) and `reduce` the `blocks` as method.
`PU` is a set only for one block and `U ≠ {0}` (a cell for several blocks, the numeric zero for
`U = {0}`), and then the second step stops with a MATLAB error, while with several blocks `PU` is
never reduced.

**`reach` — cora-issue, `decomp`, continued.** The calls of `priv_checkSpecification` for step 1 (l. 86) pass the cell `Rti`, not `recompose(Rti)`, which only an `'invariant'` specification reads.
Formalized for the offset in `ℝ` (`LinearSys.decompOutputCora`, with a counterexample theorem) and
the reduction call for the number of blocks and `U` (`LinearSys.decompReducePUCora`, `none` the
error) (read from the source, not run).
([`LinearSys.decompOutputCora`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachDecompCora.lean),
[`LinearSys.decompOutputCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachDecompCora.lean),
[`LinearSys.decompReducePUCora_crash`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachDecompCora.lean)).

**`reach` — cora-issue, `adaptive`.** CORA's `@linearSys/private/priv_reach_adaptive.m` reads, for a
step in input piece `idx = find(t >= tu,1,'last')` (`aux_uTrans_vTrans`, l. 635-662),
`uTrans = uTransVec(:,idx)` but `vTrans = vTransVec(:,idx+1)`, the comment saying that the
time-point set at the end of the step needs the next column. `canonicalForm` gives
`vTransVec = D*[uTransVec, 0] + k + ...` (one column per piece, a last one for the time after it),
and `aux_outputset` (l. 667-752) adds this one `vTrans` to the time-interval set and to the
time-point set. `aux_maxTimeStep` (l. 1059-1076) keeps each step inside one piece, so inside piece
`idx` the output carries `D*u_(idx+1)` and in the last piece `0`, where `priv_reach_standard` uses
`v(:,k)` for the interval and `v(:,k+1)` for the point. For `linearSys(-1,1,0,1,1)` (`ẋ = -x + u`,
`y = x + u`), `R0 = {0}`, `params.uTransVec = [0 1]`, `params.tu = [0 1]`, `tFinal = 2`:
`vTransVec = [0 1 0]`. On `[0,1)` the input is `0`, `x = 0` and `y = 0`, but the output set is `{1}`
(all error generators are zero), and on `[1,2]` the true `y = x + 1` is shifted by `0`. Unsound when
`D*u` differs between pieces.

**`reach` — cora-issue, `adaptive`, continued.** Formalized as the column index
(`LinearSys.adaptiveVTransCora`, against `LinearSys.pieceOffset`) with a counterexample theorem for
`vTransVec = [0 1 0]` (read from the source, not run).
([`LinearSys.adaptiveVTransCora`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachAdaptiveOutputOffsetCora.lean),
[`LinearSys.adaptiveVTransCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/ReachAdaptiveOutputOffsetCora.lean)).

**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`trajectoryError` — float layer.** As CORA.cpp computes it. Every rounded coefficient is an
interval (`Aⁱ` by `matPow`, `1/i!` by `invFactorialBounds`, the powers of the times directed, those of
`tc` by `Interval.powLo`/`powHi`). An interval of times is one number for the whole zonotope
(`Zonotope.smulInterval`, `Zonotope.smul_mem_smulInterval`), CORA's `matZonotope(c,g) * zonotope`. `W` is not CORA's rounded `expm` of
`|A|tmax` but encloses it by scaling and squaring (`expRemainderSquaringFloat`), and the result is
`none` past `128` halvings. The flow correction stands inside the bracket that `[tmin, tmax]`
multiplies and the remainders are one box, both smaller than CORA's sets. The outputs along `n` are
bounds in interval arithmetic. The proof takes `GuardMap.abstractionError_decomp` at the constant
input, for a start in `R₀` and for the start `0`.

**`verify` — float layer.** route a — the loop in floats: `verifyFloat` takes `reachFn`,
`innerApprox`, `distG`, `distF` at the float zonotope, constrained zonotope and halfspace polytope.
`verifyFloat_safe` and `verifyFloat_violated` give the specification and its refutation, relative to
`IsVerifySoundFloat` (the sign of each distance meaning containment or meeting). Every float
comparison is trusted only when it answers `true` (`le`, `ltStrict`), so a verdict needs a certified
test and `none` claims nothing. The aggregated distances are exact folds without a `zero` baseline,
and `ε_max`'s tenth and nine tenths are rounded, which steers precision only.

**`verify` — the support-function and STL variants.** The support-function variant
(`priv_verifyRA_supportFunc.m`, HSCC'23): `supportLower` is its lower-bound recursion, every value
of which a reachable state takes, and an `unsafe` from `verifyHalfspace` on those bounds names a
falsifying run, a Carathéodory `IsCanonicalTrajectory` from `supportCounterexample`'s initial state
under its piecewise-constant inputs (`counterexample_of_verifyHalfspace_violated`).
`interpolated_run_mem` is the GJK variant's interpolated counterexample.

**`verify` — the support-function and STL variants, continued.** Real layer only · the STL variant
(`priv_verifySTL_kochdumper.m`, [Kochdumper and Bak
2024](../../2024/kochdumper-nahs-stl-lti-verification.md)):
[`STL.automatedVerification`](../../../src/CORALean/Specification/STL/Operations/AutomatedVerification.lean)
is its loop,
[`STL.factorCheck`](../../../src/CORALean/Specification/STL/Operations/FactorCheck.lean) its model
checking over the unsafe factors
[`STL.unsafeFactors`](../../../src/CORALean/Specification/STL/Operations/UnsafeFactors.lean) of the
reachable set's polytopes, with
[`STL.automatedVerification_sound`](../../../src/CORALean/Specification/STL/Theorems/AutomatedVerificationSound.lean)
and
[`STL.factorCheck_sound`](../../../src/CORALean/Specification/STL/Theorems/FactorCheckSound.lean):
relative to oracles for the reachable set and the program (26), `some true` verifies and
`some false` falsifies. The reachability algorithm (Alg. 1), its dependency preservation and the
conversion of the formula to RTL are not here.

**`verify` — cora-issue, `aux_evaluatePredicate`.** CORA's
`@linearSys/private/priv_verifySTL_kochdumper.m`, `aux_evaluatePredicate`, loops over the unsafe
sets of a predicate, stores `list(i) = res` (`1` disjoint, `0` contained and returned at once, `3`
and `2` partially intersecting) and ends `res = max(list(i))` (l. 955) — the last set's code, not
`max(list)`. A reachable set meeting an earlier unsafe set but disjoint from the last one is coded
`1`: in `ℝ¹`, `R = [-1, 1]` against `x ≤ 0` and `x ≤ -5` (a halfspace skips `isIntersecting`, so the
quick checks decide) gets `1`, `2` for the first set alone. `aux_modelCheckReachSet` copies entries
below `2` into `predInt`/`predPoint` and `sampledTime` (`evalPredicates`) turns `1` into `true`, so
no factor constraint from the missed set is formed. Formalized as printed
(`STL.evaluatePredicateUnionCora`). At the verdict: the unsafe sets `aux_safe2unsafe` builds are
polytopes, so the full `isIntersecting` check runs, but it cannot lower a set the reachable set
meets. On `ẋ = 0` (`A = 0`, `B = 0`, `U = zonotope(0)`) from `R0 = [-2, 0]` with
`G_[0,1] ((-1 ≤ x ≤ 1) ∨ x ≥ 10)` the unsafe sets are `x ≤ -1 - eps ∧ x ≤ 10 - eps`, then
`1 + eps ≤ x ≤ 10 - eps`.

**`verify` — cora-issue, `aux_evaluatePredicate`, continued.** Every reachable set is `R0`, meets
the first (code `2`) and misses the second (code `1`), so every code is `1`, `evalPredicates` gives
`stl(true)` and the first iteration returns `res = true` (l. 221) although the run `x ≡ -2` violates
the formula. The path is modelled as printed (`STL.verifySTLKochdumperGloballyCora`,
`STL.safeToUnsafeCora`, `STL.evaluatePredicateUnionPolytopeCora`), for every `isIntersecting`
answering `true` on meeting sets. Not run in MATLAB.
([`STL.evaluatePredicateUnionCora_lastOnly_counterexample`](../../../src/CORALean/Specification/STL/Counterexamples/EvaluatePredicateUnionCora.lean),
[`STL.verifySTLKochdumperGloballyCora`](../../../src/CORALean/Specification/STL/Counterexamples/VerifySTLKochdumperGloballyCora.lean),
[`STL.safeToUnsafeCora`](../../../src/CORALean/Specification/STL/Counterexamples/VerifySTLKochdumperGloballyCora.lean),
[`STL.evaluatePredicateUnionPolytopeCora`](../../../src/CORALean/Specification/STL/Counterexamples/VerifySTLKochdumperGloballyCora.lean),
[`STL.verifySTLKochdumperGloballyCora_unionLastOnly_counterexample`](../../../src/CORALean/Specification/STL/Counterexamples/VerifySTLKochdumperGloballyCora.lean)).

**`verify` — cora-issue, `priv_verifyRA_zonotope`.** CORA's
`@linearSys/private/priv_verifyRA_zonotope.m`: `d_Fo` starts at `-Inf` (l. 64) and is set to
`aux_distanceIntersectionZono` (l. 191), `2*sqrt(sum(rad(interval(Z & P)).^2))`, wherever
`aux_intersectionCheckFast` finds the outer set meeting the unsafe set (l. 189). The do-until loop
ends at once on `d_Go <= 0 && d_Fo <= 0` (l. 256) and `res = (d_Go <= 0) && (d_Fo <= 0)` (l. 280). A
single-point intersection has `d_Fo = 0`, which `<= 0` accepts, although the closed unsafe set is
met (`check` uses `~contains`). In `ℝ¹`, `ẋ = 0` from `[-1, 1]` against `x ≥ 1`: the reachable set
is `[-1, 1]`, contains `1`, and the verdict is `true`. Read from the source, not run in MATLAB.
`priv_reach_adaptive` leaves the specification time alone at `checkval = 0` (l. 612-624), so it does
not catch the touch earlier. Two related readings, neither a soundness issue in `ℝ`.
`aux_intersectionCheck` is the LP `min 1ᵀa` over `c + Gα − x ∈ [−a, a]`, `x ∈ P`, whose optimum is
`0` exactly where the sets intersect. So the exact `== 0` tests (ll. 606, 609) are correct in `ℝ`
and fragile in floating point (a tiny positive optimum or an empty `fval` from a failed solve counts
as disjoint, and `setdiff` then removes the time interval as verified).

**`verify` — cora-issue, `priv_verifyRA_zonotope`, continued.** And that optimum is a 1-norm `>= 0`,
so the falsification test `d < 0` on the inner approximation (l. 217) never fires and the early
`res = false` is dead (the loop ends at `d_Fi == 0`, l. 256, and the verdict then rests on `d_Fo`
alone). Modelled as printed for one outer set, one unsafe set and no safe set in `ℝ¹`
(`LinearSys.verifyRAOuterVerdictCora`). The refinement of `emax` and the inner approximation are not
modelled, the loop ends whatever they give.


**`verify` — the zonotope variant, one pass, sound.**
[`LinearSys.verifyZonotopePassFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonotopePassFloat.lean)
runs the steps of `priv_reach_adaptive` on a given grid of step sizes, full steps and reduction
budgets. The grid is CORA's tuning and is not checked. CORA's point `expm(AΔt)` becomes a ball
(`MatExp.expBallFloat`), and `e^{At_k}` a product with a scaled error. The varying input keeps
the remainder that CORA drops. The time-interval set is CORA's `linComb` plus `F` and `G u_c` as
boxes. A flag `false` is undecided, never read as disjoint
([`LinearSys.verifyZonotopePassFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopePassFloat.lean),
from the step
[`LinearSys.verifyZonoStepFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoStepFloat.lean)).

**`reach` — `adaptive`, the error bookkeeping.**
[`LinearSys.linErrorBoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/LinErrorBoundFloat.lean)
is one call of a method of CORA's `linErrorBound`, the class `priv_reach_adaptive` tunes its steps
by, in CORA.cpp's order at nearest; the constructor is
[`LinearSys.linErrorBoundInitFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/LinErrorBoundInitFloat.lean).
The oracle replays a sequence of calls (`linearSys.linErrorBound`). `computeErrorBoundReduction`
takes `e^{AΔt}` as an input. Tuning only: no soundness statement.

**`reach` — `adaptive`, the run.**
[`LinearSys.reachAdaptiveTuningFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachAdaptiveTuningFloat.lean)
is CORA.cpp's `priv_reach_adaptive` (the tuning run of `verify`) in its order at nearest, with its
Taylor cache, Gauss-Jordan inverse and Jacobi 2-norm. The oracle replays runs on one cache and
save data (`linearSys.reachAdaptive`); `e^{AΔt}` and libm's weights of the correction matrices
are inputs. Tuning only: no soundness statement.

**`reach` — `standard`, a proved run with a fixed step.**
[`LinearSys.reachStandardSoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachStandardSoundFloat.lean)
makes the proved step of the adaptive run at one step size and reduces the varying input's
generators to the zonotope order. It carries the initial set and the input's solution separately and
maps no set twice, so it takes the place of `standard` and `wrapping-free`. Its sets hold every
output over each step and at its end
([`LinearSys.reachStandardSoundFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachStandardSoundFloatOuter.lean)).

**`reach` — `standard`, from a polynomial zonotope.**
[`LinearSys.reachStandardPolySoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachStandardPolySoundFloat.lean)
is the run from the zonotope of all generators, its sets read over the factors of the initial set: the
dependent generators are carried and never reduced
([`LinearSys.VerifyZono.toSetAt_subset_fiber`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoPolyZonotopeFiber.lean)
reads a set at given factors). Each set holds the outputs at the factors of their initial
state
([`LinearSys.reachStandardPolySoundFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachStandardPolySoundFloatOuter.lean)).

**`reach` — `standard`, a step of any norm.**
The series of a step's enclosures need a moderate `‖AΔt‖`. Where they are refused,
[`LinearSys.verifyZonoLevelSubstepsFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonoLevelSubstepsFloat.lean)
composes them from `2ᵏ` substeps with balanced norm at most 1: the exponentials at the substeps, the
chord between them, and the mean of the input
([`LinearSys.verifyZonoLevelSubstepsFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoLevelSubstepsFloatSound.lean)).
The standard reach, the stays of a hybrid automaton and the pass of `verify` by zonotopes use it. A
step that the series take is unchanged. The adaptive reach halves a refused step, as before.

**`reach` — `adaptive`, a proved run.**
[`LinearSys.reachAdaptiveSoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/ReachAdaptiveSoundFloat.lean)
replaces the tuning run: it takes its steps `T / 2^i` from one dyadic grid and computes its own
enclosures, one level at a time. Every step is the proved
[`LinearSys.verifyZonoStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonoStepFloat.lean).
The step size is halved until the error read off the set is within `emax`, and doubled where there
is room. The steps cover `[0, T]`, and their sets hold every output over them and at their ends,
whatever was chosen
([`LinearSys.reachAdaptiveSoundFloat_outer`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ReachAdaptiveSoundFloatOuter.lean)).

**`reach` — `adaptive`, its error and `verify`.** The error is [1, Prop. 1-4 and 9] read off the
computed set, output by output and then in the 2-norm. Every step keeps it within the bound; that
it bounds the Hausdorff distance is the paper's argument, not a theorem about the floats. The run is
`verifyZonotopePassFloat` on the grid it chose, float by float
([`LinearSys.verifyZonotopePassFloat_eq_reachAdaptiveSoundFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopePassFloatEqReachAdaptiveSoundFloat.lean)),
so a verification needs no second pass. The oracle serves it at every dtype
(`linearSys.reachAdaptiveSound`).

**`verify` — the zonotope variant, the weighted carry.** The scaled errors grow by the balanced
norm of `e^{AΔt}` per step, which explodes for a non-normal or an undamped `A`. An optional Lyapunov certificate
`P` of `A`, checked by `Krylov.lyapunovCertificateFloat`, carries the errors in the gauge
`√(x'Px)` as well, and each step keeps the smaller of the two bounds. Without a certificate, or with
a rejected one, the pass computes the same bits as before
([`LinearSys.verifyZonoStepFloat_weight`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoStepFloatWeight.lean)).

**`verify`, `reach` — the curvature from the speed.** CORA bounds the bend of the flow over a step by
`[F] ⟨c, G⟩ + [G] u`. Near an equilibrium the two terms cancel, but their boxes do not. Since `F_τ = G_τ A`,
the bend is `G_τ (A z + u)`, a bound that shrinks with the speed. It is an option of
[`LinearSys.verifyZonoStepFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonoStepFloat.lean)
and so of every proved run above and of the hybrid reach; without it the bits are CORA's order as
before. The same theorem proves both
([`LinearSys.verifyZonoStepFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoStepFloat.lean)).

**`verify` — the zonotope variant, its checks.** A safe set holds where an upper bound of the
support along each row is below the offset
([`LinearSys.dotProduct_le_verifyZonoSupportUpFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonoSupportUpFloat.lean)).
CORA decides an unsafe set by a linear program with a tolerance; here a Farkas certificate does,
from each row alone or, in the plane, from two rows by Cramer's rule
([`LinearSys.verifySpecHoldsFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifySpecHoldsFloat.lean)).
CORA's Girard reduction moves the smallest generators into the box
([`LinearSys.mem_verifyBoxOutFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyBoxOutFloat.lean),
[`LinearSys.mem_verifyGirardReduceFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyGirardReduceFloat.lean)).

**`verify` — the zonotope variant, the run.**
[`LinearSys.verifyZonotopeRunFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonotopeRunFloat.lean)
runs CORA's passes on their given grids. Each specification keeps its unverified times, and a
step whose output set holds it removes the step's interval. CORA falsifies through an inner
approximation and a tolerance; here a falsification is a witness: an initial point and a
constant input whose enclosed output violates the specification
([`LinearSys.verifyZonotopeWitnessFloat_violated`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeWitnessFloat.lean)).
Verified means every specification holds on `[0, t_f]`; undecided claims nothing
([`LinearSys.verifyZonotopeRunFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeRunFloat.lean)).

**`verify` — the zonotope variant, the search.** Between the passes CORA chooses, and the verdict
is sound for any choice. The first error bound comes from sampled trajectories
([`LinearSys.verifyZonotopeInitErrorFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonotopeInitErrorFloat.lean),
the first by CORA.cpp's `ode45`,
[`LinearSys.simulateOde45Float`](../../../src/CORALean/ContDynamics/LinearSys/Operations/SimulateOde45Float.lean)),
a suggestion of which only the sign is proved
([`LinearSys.verifyZonotopeInitErrorFloat_pos`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeInitErrorFloatPos.lean)).

**`verify` — the zonotope variant, the distances.** A pass's output sets are measured against the
specifications. How far a set reaches out of a halfspace is bounded from above
([`LinearSys.sub_le_verifyContainmentFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyContainmentFloatLe.lean)).
The distances of the inner approximation and of the hull of an intersection are linear programs,
whose real meaning is proved
([`LinearSys.verifyReachProgramFloat_meaning`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyReachProgramFloatMeaning.lean),
[`LinearSys.verifyGapProgramFloat_meaning`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyGapProgramFloatMeaning.lean),
[`LinearSys.verifyHullProgramFloat_meaning`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyHullProgramFloatMeaning.lean));
their float values are the solver's, which an exact check can bound
([`IndexedProgram.certify_encloses`](../../../src/CORALean/Global/LinProg/Certify/Theorems/SolveIndexedCertifyEncloses.lean)).

**`verify` — the zonotope variant, the next pass.**
[`LinearSys.verifyZonotopeRefineFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyZonotopeRefineFloat.lean)
picks the next error bound by the distances, positive and at most `0.9` of the last
([`LinearSys.verifyZonotopeRefineFloat_next`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeRefineFloatNext.lean)),
so after `k` refinements at most `0.9^k` of the first
([`LinearSys.verifyZonotopeRefineFloat_progress`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeRefineFloatProgress.lean)).
Every candidate of a violation is an initial point and an input at a time of the horizon
([`LinearSys.verifyZonotopeWitnessesFloat_mem`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyZonotopeWitnessesFloatMem.lean));
only the witness check above makes it a verdict.

**`verify` — CORA.cpp's Krylov variant, the windows.** CORA.cpp only: the AFF scripts RND02 and
RND04–06 call `reachSuppFuncsKrylov`, which CORA v2026.1.0 lacks.
[`LinearSys.verifyKrylovWindowsFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyKrylovWindowsFloat.lean)
builds CORA.cpp's restart windows of `e^{tA'} w` on a given plan (order, steps). Each window
restarts Arnoldi from its float start and carries the start's error by `e^{L μ_A⁺}`; the next
start adds the ball of `e^{LH}` and its rounding. A start whose squares underflow is scaled by its
largest entry first
([`Krylov.startNormFloat`](../../../src/CORALean/ContDynamics/LinearSys/Krylov/Operations/StartNormFloat.lean)). With a certificate `(P, L, a, σ)` of `A'`, the
window's error is the smaller of that and the Lyapunov carry (`Krylov.windowErrorBoundFloat`)
of the earlier windows' transition errors, as CORA.cpp's `carry_min`
([`LinearSys.verifyKrylovWindowsFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyKrylovWindowsFloat.lean)).
On RND02 and RND04–06 the Gershgorin carry alone overflows. The plan search and the solve of the
certificate are CORA.cpp's tuning; the certificate is checked.

**`verify` — CORA.cpp's Krylov variant, the bounds.**
[`LinearSys.verifyKrylovBoundsFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyKrylovBoundsFloat.lean)
is CORA.cpp's `Stepper::next_margin`: per step the support of `w' x(t)` from the window's rows.
The point `expm(HΔt)` becomes a ball whose iterates carry a scaled error. A window's first step
starts from its own `W e₁`; CORA.cpp's `previous_` keeps the last window's value, in another
basis. The bounds hold for every initial point and input
([`LinearSys.verifyKrylovBoundsFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyKrylovBoundsFloat.lean),
the input by [`LinearSys.dotProduct_le_of_mem_inputReach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/DotProductLeOfMemInputReach.lean)).

**`verify` — CORA.cpp's Krylov variant, one pass.**
[`LinearSys.verifyKrylovPassFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyKrylovPassFloat.lean)
is one pass of `aux_pass` for a given step size. `true` means every group holds on every step
([`LinearSys.verifyKrylovPassFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyKrylovPassFloat.lean));
`false` is undecided. The halving loop and `hopeless` are tuning and are not formalized.

**`verify` — cora-issue, `priv_verifyRA_supportFunc`.** CORA's
`@linearSys/private/priv_verifyRA_supportFunc.m` bounds the support of the curvature set `F X₀`
along `ℓ` by `ℓ'(F_c c) + Σ|ℓ'(F_c G)| + |ℓ'v|`, `v = F_r Σ|[c G]|` (`dist.Cbloat`, ll. 257-258 and
388-390, the same for `G u`). The code's comment says `v` "requires diag(.)": it is the radius of a
box about the origin, whose support is `|ℓ|'v ≥ |ℓ'v|`. With `F = [0 ± I]`, `X₀ = {(1, 1)}` and
`ℓ = (1, -1)` CORA's term is `0`, while `diag(1, -1) ∈ F` reaches `2`
([`LinearSys.verifySupportFuncCurvatureCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifySupportFuncCurvatureCora.lean)).
The time-interval bound is then no upper bound. Read
from the source, not run in MATLAB.

**`verify` — cora-issue, `priv_verifyRA_supportFunc`, continued.** Two linear indices read one
column of a matrix. With an uncertain input the time-interval test is
`all(dist.affine_ti{s}(k) + dist.overPU(k+1,s) < 0)` (l. 606) on the `nrSteps × 2` matrix of the
step's start and end distances (l. 421), so it reads the start only; `[-1, 1]` with `overPU = 0` is
verified although its end is `1 > 0`
([`LinearSys.verifySupportFuncIntervalTestCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifySupportFuncIntervalColumnCora.lean)). The time-point
test `any(dist.affine_tp(k+1) > 0)` (l. 342) reads the first halfspace only, so a positive distance
of another one is no falsification there
([`LinearSys.verifySupportFuncFalsifyTestCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifySupportFuncFalsifyColumnCora.lean)). CORA.cpp
reads both ends and every halfspace. Read from the source, not run in MATLAB.

**`verify` — the support-function variant's matrices, in floats.** `priv_verifyRA_supportFunc.m`
takes `e^{AΔt}` from a point `expm`, and cuts the Taylor sums of `F` and `G` (`aux_intmat`) and
of the particular solutions where a term no longer changes them, with no remainder: none of them
is an enclosure. `F` and `G` are repaired with CORA's stopping rule kept:
[`MatExp.verifyCorrectionStateFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/VerifyCorrectionStateFloat.lean) and
[`MatExp.verifyCorrectionInputFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/VerifyCorrectionInputFloat.lean) sum the
same terms rounded outward and add the remainder past the last order through a diagonal scaling
([`MatExp.scaledRemainderFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ScaledRemainderFloat.lean), balanced by
[`MatExp.balanceScalesFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/BalanceScalesFloat.lean)), which keeps the bound
small where `‖AΔt‖` is in the thousands. Their enclosures are
[`MatExp.expDiff_mem_verifyCorrectionStateFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/VerifyCorrectionStateFloat.lean) and
[`MatExp.expIntegralDiff_mem_verifyCorrectionInputFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/VerifyCorrectionInputFloat.lean).
The particular solutions of an input are in the input's step below.

**`verify` — the support-function variant, sound.**
[`LinearSys.verifySupportFuncFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifySupportFuncFloat.lean)
runs CORA's passes for `ẋ = Ax + Bu`, `u ∈ u_c + G_U[-1, 1]^k`: the step `t_f / 128`, shrunk by `1/4` until every
row is verified or a time point falsified (CORA: `100` and `0.2`, whose steps can end past `t_f` in floats; both
are parameters of the run). `e^{AΔt}` is a float matrix `D̃` with a bound `r` on
`‖S⁻¹(e^{AΔt} − D̃)S‖` in the balanced scales `S`
([`MatExp.expBallFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpBallFloat.lean)).
The rows `ℓ̃_k = ℓ̃_{k−1} D̃` are kept as computed; the weighted error of each against
`ℓ e^{kΔtA}` is at most `Y acc_k`, `acc_{k+1} = f acc_k + δ_k` with the step's error `δ_k`
([`MatExp.weightedSum_vecMul_le`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/WeightedSumVecMulLe.lean))
and `Y ≥ κ`, `f ≥ e^{μ⁺Δt}` from a bound `κ e^{μt}` of `‖S⁻¹e^{tA}S‖`: `κ = 1` and `μ` the balanced log norm
([`MatExp.logNormUpFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/LogNormUpFloat.lean)),
or an energy weight's where it is accepted.

**`verify` — the support-function variant, the energy weight.** A second-order system
`A = [[0, I, 0], [−K, −C, F], [0, 0, 0]]` (the beams, the space station) grows in no log norm, but
its energy does not grow:
[`MatExp.energyWeightFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/EnergyWeightFloat.lean)
recognises the form exactly (anything else falls back to the log norm) and proposes
`P = blockdiag(DK, D, βI)`, `D` a diagonal mass that symmetrizes `K`.
[`MatExp.energyGrowthFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/EnergyGrowthFloat.lean)
checks it in powers of two `σ ≈ 1/√P_ii`: `P̃ − aI` and `2rP̃ − P̃Ã − (P̃Ã)ᵀ`, `r = 1/t_f`, are
certified positive semi-definite by a Cholesky factor (`Ellipsoid.psdCheck`), which gives
`‖S⁻¹e^{tA}S‖ ≤ κ e^{rt}` with `κ = √(b/a) maxᵢ σᵢ/sᵢ √(Σⱼ (sⱼ/σⱼ)²)`
([`MatExp.norm_scaleConj_exp_le_energyGrowthFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/EnergyGrowthFloat.lean)).
Once per run; the passes keep the balanced scales `s`.

**`verify` — the support-function variant, given candidates.** A system of another form, undamped or
growing, needs a weight of its own: a run takes a list of rates, each with a weight or none, and
uses the first that is accepted. Any weight at any rate is checked the same way
([`MatExp.energyGrowthOfWeightFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/EnergyGrowthOfWeightFloat.lean),
[`MatExp.norm_scaleConj_exp_le_energyGrowthOfWeightFloat`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/EnergyGrowthOfWeightFloat.lean)).

**`verify` — the support-function variant, the input.** One step's input is CORA's
`aux_Pu`/`aux_overPU`/`aux_underPU` for `u₀ = Bu_c` and `M = BG_U`:
[`LinearSys.verifyInputSolutionFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifyInputSolutionFloat.lean)
sums the orders `[Δt^{i+1}/(i+1)!] Aⁱ` on the boxes of `u₀` and `M` until CORA's test stops them,
and bounds the rest by the scaled remainder; its enclosure is
[`LinearSys.verifyInputSolutionFloat_mem`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyInputSolutionFloat.lean),
from the Taylor form of an input's contribution
([`LinearSys.exists_eq_taylor_add_of_mem_inputReach`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/ExistsEqTaylorAddOfMemInputReach.lean)).
The constant part splits off
([`LinearSys.inputReach_image_add`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachImageAdd.lean)),
and over `k` steps an input contributes one step's part per step, carried by `e^{jΔtA}`
([`LinearSys.mem_inputReach_iff_sum`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/MemInputReachIffSum.lean)).

**`verify` — the support-function variant, the input along a row.** The pass adds `ℓ̃'w` from above and below
([`LinearSys.dotProduct_le_verifyBoxDotUpFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyBoxDotUpFloat.lean),
[`LinearSys.verifyBoxDotDownFloat_le_dotProduct`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyBoxDotDownFloat.lean)),
the outer support of the varying part
([`LinearSys.dotProduct_le_verifyInputOuterFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyInputOuterFloat.lean)),
the inner one for falsification
([`LinearSys.verifyInputInnerFloat_le`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyInputInnerFloat.lean)),
and `ℓ̃'G u₀` to a step's curvature term. Without an input no series is computed, and without a
constant input no `G`. Unlike CORA, the horizon of a pass also shrinks with an input set.

**`verify` — the support-function variant, its verdicts.** A time point's distance
is bounded from above
([`LinearSys.dotProduct_le_verifySupportUpFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifySupportUpFloat.lean))
and below; a step is verified when the larger end plus the curvature term `ℓ̃'F_c X₀ + |ℓ̃|'F_r v`
([`LinearSys.dotProduct_le_verifyCurvatureUpFloat`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyCurvatureUpFloat.lean))
is below `0`. The times are exact rationals, and no unverified interval is dropped
([`LinearSys.mem_Icc_of_not_mem_verifyTimeSetdiff`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifyTimeSetdiff.lean)).
[`LinearSys.verifySupportFuncFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifySupportFuncFloat.lean):
`true` holds every row over `[0, t_f]` for all of `X₀` and every input, `false` names a time and a
row that a point of `X₀` and an input violate. Without an accepted energy weight, `Y` overflows where `μ⁺ t_f` is large: those
runs return no verdict.

**`verify` — the support-function variant, on the states that the outputs see.** The error bound of the rows
grows with every growing state, also with one that no row of the output sees: for `A = diag(-1, g)`, `x₀ = (1, 0)`
and `x₁ ≤ 1.01` there is no verdict from `g = 58` on.
[`LinearSys.verifySupportReducedFloat`](../../../src/CORALean/ContDynamics/LinearSys/Operations/VerifySupportReducedFloat.lean) runs the passes for the
system of the states that a row reaches through the nonzeros of `C_s`, `C` and `A`
([`LinearSys.outputStates`](../../../src/CORALean/ContDynamics/LinearSys/Operations/OutputStates.lean)), and its verdict holds for the whole system
([`LinearSys.verifySupportReducedFloat_sound`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/VerifySupportReducedFloat.lean)): the outputs are the
same, since the selection of the states carries runs to runs
([`LinearSys.inputReach_select`](../../../src/CORALean/ContDynamics/LinearSys/Theorems/InputReachSelect.lean)).

**`verify` — cora-issue, `priv_verifyRA_supportFunc`, the short intervals.** `aux_removeFromUnsat`
ends with `idxRemove = abs(FGunsat(:,2) - FGunsat(:,1)) < 1e-14` (ll. 1075-1076) and drops those
intervals, on any time scale. With `Δt < 1e-14` a whole unverified step goes, and `true` then
covers times no pass verified: `[17·10⁻¹⁵, 18·10⁻¹⁵]` leaves nothing
([`LinearSys.verifyTimeDropCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/Counterexamples/VerifyTimeSetdiffCora.lean)).
Run in MATLAB: the rotation `ẋ = ω [0 -1; 1 0] x`, `ω = π / (35·10⁻¹⁵)`, from `(1, 0)` against
`x₂ ≤ 0.999` over `10⁻¹³` is verified, although `x₂ = 1` at `17.5·10⁻¹⁵`; scaled to seconds it is
falsified. `LinearSys.verifySupportFuncFloat` falsifies it at `1.72·10⁻¹⁴` in its second pass.

**`verify` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): partly confirmed. The short intervals: `verify(linearSys('rot',w*[0 -1;1 0],zeros(2,1),[],[0 1]), params, options, specification(polytope(1,0.999),'safeSet'))` with `w = pi/35e-15`, `params.tFinal = 1e-13`, `params.R0 = zonotope([1;0])`, `params.U = zonotope(0)`, `options.verifyAlg = 'reachavoid:supportFunc'` returns `res = 1` (1 iteration, 100 steps of `1e-15`), while `sin(w*17.5e-15) = 1`; the same system scaled by `1e15` returns `res = 0`, falsified at `17.2`. The other witnesses are Lean models of the code as printed (supportFunc curvature term and linear indices, zonotope touch), not run.

**`reachInner` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for linearSys(-1,3,1,1,2) from 0 with U = 1 +- 0.1 the output at t = 1 is given as 9.739 to 11.318, the outputs are 4.139 to 4.918; for linearSys(-1,1,0,1,0,0,1,1) with U = +-0.1 and W = 5 the state is given as -0.063 to 0.063, the states are 3.097 to 3.224 (confirmed).

**`verify` — cora-issue, `priv_verifyRA_supportFunc`, a zonotope as disturbance or noise.** `aux_canonicalForm` (l. 719-724) maps `params.W` by `E` and `params.V` by `F` only if they are intervals. A zonotope is taken as it is, so for a large `E` or `F` the set is too small and an unsafe system is verified. MATLAB R2024b, CORA v2026.1.0 (904a444): verify(linearSys(-1,1,0,1,0,0,1,2),params,options,specification(polytope(1,1.5),'safeSet')) with R0 = +-0.01, U = +-0.1, V = zonotope(0,1), tFinal = 1 and 'reachavoid:supportFunc' returns 1, the output reaches 2; the same with E = 2, W = zonotope(0,1) and the bound 1 returns 1, the state reaches 1.33; 'reachavoid:zonotope' returns 0 for both (confirmed).

**`falsify` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): R0 = {(5,5)} with falsifyAlg 'koopman' returns res 1 with x0 = [4 4]; params.u = zeros(1,20) with nrConstInp = 5 errors: Unable to resolve the name 'parmas.u' (singleOpt, koopman, monteCarlo); falsifyAlg 'multiopt' errors CORA:wrongFieldValue (confirmed).

**`falsify` — CORA.cpp's checked run.** The system is read as a nonlinear one with affine equations; the run exists and violates the specification:
[`NonlinearSys.falsifyTreesFloat_sound`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/FalsifyTreesFloatSound.lean).
