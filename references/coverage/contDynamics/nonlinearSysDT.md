# contDynamics/@nonlinearSysDT

CORA methods of `contDynamics/@nonlinearSysDT/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NonlinearSysDT`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `computeGO` | float | [`NonlinearSysDT.computeGO`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ComputeGO.lean), [`NonlinearSysDT.computeGO_state`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ComputeGOState.lean), [`NonlinearSysDT.computeGO_output`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ComputeGOOutput.lean) · float: [`NonlinearSysDT.computeGOFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ComputeGOFloat.lean), [`NonlinearSysDT.computeGOFloat_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ComputeGOFloatOuter.lean), [`NonlinearSysDT.computeGOFloat_outer_of_enclosesAt`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ComputeGOFloatOuterOfEnclosesAt.lean), [`NonlinearSysDT.FloatJacModel.ofDynExpr_enclosesAt`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/FloatJacModelOfDynExprEnclosesAt.lean), [`NonlinearSysDT.generalOutputDynExpr_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/GeneralOutputDynExprOuter.lean) | Real side: exact, an identity and not an enclosure: for every run `x`, `u` of the system, `x(k+1) - x_ref(k+1) = A{k} (x(0) - x0) + ∑_j B{k,j} (u(j) - u_ref(j)) + ∑_j F{k,j} L_j` and `y(k) - y_ref(k) = C{k} (x(0) - x0) + ∑_j D{k,j} (u(j) - u_ref(j)) + ∑_j E{k,j} L_j`, with `L_j = [L_x; L_y]` the `linResidual` of `f` and of the output equation at `(x_ref(j), u_ref(j))`, the residual itself, so nothing is claimed about its size. Real layer (`noncomputable`: real Jacobians by `fderiv`). `x0` is a point (CORA takes the center of a set), the output equation `out_mFile` the system's own `g`, the cells CORA leaves empty (`j > k`) are `0`, `n_k` bounds which steps are read; `compute_params = false` (only the reference run) is not a separate row. Details below. |
| `display` | out-of-scope | n/a — plotting/display |  |
| `executeObserver` | float | [`NonlinearSysDT.observeStripBasedFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ObserveStripBasedFloat.lean), [`NonlinearSysDT.observeStepFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ObserveStepFloat.lean), [`NonlinearSysDT.observeStripBasedFloat_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ObserveStripBasedFloatOuter.lean), [`NonlinearSysDT.observeStepFloat_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ObserveStepFloatOuter.lean) | route a — outer: the five algorithms of `options.alg` (`VolMin-A`, `VolMin-B`, `FRad-A`, `FRad-B`, `FRad-C`) each set `intersectionType` and `intersectionTechnique` (the gain) and call `observe_stripBased`, so they are one loop at five gains. `observeStripBasedFloat_outer`: every run `x(k+1) = f(x(k), u(k)) + w(k)` whose outputs meet the strips and whose states lie in their steps' certified regions is in the set at every step, for every gain; `𝕋 := ℝ` is the real case. Not in `RunnableFloat`: a `LinStep` carries a proof certificate, as for `NonlinearSysDT.reach`; cora-issue — `observe` accepts `params.U` but no observer reads it (see the [`linearSysDT` `executeObserver`](linearSysDT.md) row) ([`LinearSysDT.observePropagation_input_set_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObservePropagationInputSet.lean)). Details below. |
| `falsify` | out-of-scope | n/a — solver-dependent | optimisation and wall-clock search for a falsifying trajectory |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `identify` | proved | [`NonlinearSysDT.identify`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/Identify.lean), [`NonlinearSysDT.identifyCandidate`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/IdentifyCandidate.lean), [`NonlinearSysDT.identifyCandidate_fit`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/IdentifyCandidateFit.lean), [`NonlinearSysDT.identify_le_candidate`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/IdentifyLeCandidate.lean) | partial: algorithm `dmd` only, real layer (`noncomputable`), not float. The basis `φ` (`options.basis`, `options.phi`) and the SVD `X1 = V S Wᵀ` of its values at the data are arguments (a factorization, not computed), and so is `computeError` (`err`, compared by `lt`); the data points come as `xNext`, whose interpolation to a uniform step (`uniformTimeStepSize`) and `getDataPoints` are not modelled. Guarantees, both about the data and not the dynamics: if the data obeys `x(k+1) = A' φ(x, u)` for some `A'`, the full-rank candidate reproduces `xNext` at every point exactly; and the system returned has `err` no larger than any rank's candidate. Details below. |
| `linReach` | float | [`NonlinearSysDT.linearize`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/Linearize.lean), [`NonlinearSysDT.confinement_of_subset`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ConfinementOfSubset.lean), [`NonlinearSysDT.confinement_of_subset_on`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ConfinementOfSubsetOn.lean) | route b — generic over the scalar `𝕋` (`LinStep 𝕋`: `A`, `B`, `xs`, `us` and the constant box `c` in `𝕋`, read through `toRealMat`/`toRealVec`) and the set representation, computable. The soundness theorem is outer (an enclosure), the real case being `𝕋 := ℝ`; `f` itself stays real, the step carries the box `c` enclosing `f(x✱,u✱) - A x✱`; confinement of the run to each step's region stays a hypothesis |
| `nonlinearSysDT` | float | [`NonlinearSysDT`](../../../src/CORALean/ContDynamics/NonlinearSysDT/NonlinearSysDT.lean), [`NonlinearSysDT.simulate_isTrajectory`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/SimulateIsTrajectory.lean) · float: [`NonlinearSysDT.FloatModel`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Definitions/FloatModel.lean), [`NonlinearSysDT.simulate_mem_simulateBoxFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/SimulateMemSimulateBoxFloat.lean) | route a — float: the system's float representation is a `FloatModel` (an interval extension of `f` tied to it by `Encloses`); `simulate_mem_simulateBoxFloat` says the real simulated run lies in the boxes it computes. Real side: the structure, and the theorem that the simulated sequence is a trajectory of it |
| `post` | float | [`NonlinearSysDT.reach`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/Reach.lean), [`NonlinearSysDT.reach_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuter.lean), [`NonlinearSysDT.reach_outer_of_subset`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuterOfSubset.lean), [`NonlinearSysDT.reach_outer_on`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuterOn.lean) | route b — generic over the scalar `𝕋` (`LinStep 𝕋`: `A`, `B`, `xs`, `us` and the constant box `c` in `𝕋`, read through `toRealMat`/`toRealVec`) and the set representation, computable. The soundness theorem is outer (an enclosure), the real case being `𝕋 := ℝ`; `f` itself stays real, the step carries the box `c` enclosing `f(x✱,u✱) - A x✱`; confinement of the run to each step's region stays a hypothesis |
| `reach` | float | [`NonlinearSysDT.reach`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/Reach.lean), [`NonlinearSysDT.WithSteps.reachUnion`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ReachUnion.lean), [`NonlinearSysDT.reach_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuter.lean), [`NonlinearSysDT.reach_outer_of_subset`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuterOfSubset.lean), [`NonlinearSysDT.reach_outer_on`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachOuterOn.lean), [`NonlinearSysDT.WithSteps.reachUnion_outer`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/ReachUnionOuter.lean) | route b — generic over the scalar `𝕋` (`LinStep 𝕋`: `A`, `B`, `xs`, `us` and the constant box `c` in `𝕋`, read through `toRealMat`/`toRealVec`) and the set representation, computable. The soundness theorem is outer (an enclosure), the real case being `𝕋 := ℝ`; `f` itself stays real, the step carries the box `c` enclosing `f(x✱,u✱) - A x✱`; confinement of the run to each step's region stays a hypothesis. cora-issue — CORA's `@nonlinearSysDT/reach.m` never checks the specification on the initial set, so a start in an unsafe state still gives `res = true` ([`NonlinearSysDT.reachSpecCora_initial_counterexample`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Counterexamples/IsReachSpecCora.lean)). Details below. |
| `simulate` | float | [`NonlinearSysDT.simulate_mem_reach`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/SimulateMemReach.lean) · float: [`NonlinearSysDT.simulateBoxFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/SimulateBoxFloat.lean), [`NonlinearSysDT.simulate_mem_simulateBoxFloat`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/SimulateMemSimulateBoxFloat.lean), [`NonlinearSysDT.mem_simulateDynExpr`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Theorems/MemSimulateDynExpr.lean) | route a — outer: the real run from the real value of a float start under a float input signal lies in the boxes `simulateBoxFloat` computes from an interval extension `FloatModel` of `f` (tied to `f` by `Encloses`) on point-box inputs |

## Details

**`computeGO` — float layer.** route a — outer. Float `computeGOFloat` gives the reference run
`x_ref`, `y_ref` as boxes. It gives `A{k}`, `B{k,j}`, `F{k,j}`, `C{k}`, `D{k,j}`, `E{k,j}` as
interval matrices (the Jacobians from a `FloatJacModel` of `f` and of the output equation, enclosing
each and its Jacobian blocks at every point of a box; the products `Interval.descProd`,
`Interval.matMul`, rounded outward) holding the real ones from the real value of the float `x0`,
`u_ref`. This is an enclosure and not the identity below. The residuals `L_j` are not bounded.

**`executeObserver` — the loop.** `observeStripBasedFloat` is that loop, [Le et al.
2013](../../2013/le-automatica-zonotopic-estimation.md) Alg. 1 and [Althoff
2021](../../2021/althoff-arch-state-estimation.md) Eq. 4, here for a nonlinear system. The
prediction is the system's `post`, here one step of `NonlinearSysDT.reach` at the step's
certificate, plus the disturbance `W`. The update is the measurement strips of `C x` (CORA's
`nlnsysDT.C`; `observe` refuses an output that is not linear), met together or one at a time, then
reduced.

**`executeObserver` — confinement.** The confinement of the run to each step's region stays a
hypothesis, as for `NonlinearSysDT.reach_outer`, and the gain is a parameter (the five techniques
are not computed).

**`executeObserver` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`identify` — not formalized.** No claim that the fit is least-squares for inconsistent data or
that a small `err` means a good model. `'opt'` (`fmincon`) and `'nested'` are not formalized.
`'sparse'` (SINDy) is not formalized as CORA runs it: `priv_identifySparse` calls MATLAB's `lasso`
on every row of `ẋ` (solver-dependent) and refits the surviving terms by the dynamic mode
decomposition above, whereas the sequential thresholded least squares of [Brunton et al.
2016](../../2016/brunton-pnas-sindy.md) (`Code 1`) is formalized on its own page (`sindy`, with its
fixed-point guarantees) and is not what CORA runs.

**`identify` — the `'dmd'` fit.** The `'dmd'` fit is the stacked-snapshot candidate of [Proctor et
al. 2016](../../2016/proctor-siads-dmd-control.md) (`Eq. 26`, `Eq. 28`: one SVD of the regressors,
the state and input blocks read off), with a constant `1` in the regressor for the offset `c` the
paper does not have. The paper's output SVD and reduced-order model are not part of `identify`. Its
full-rank properties, including `Ā = X' X†` (`dmdCandidate_eq_mul_pinv`), are on that page.

**`reach` — cora-issue account.** CORA's `@nonlinearSysDT/reach.m` computes the initial output set
`timePoint.set{1}` at l. 64 and checks the specification only on `timePoint.set{i+1}` inside
`for i = 1:steps` (l. 87), so the initial set is never checked and nothing else checks `R0` (`reach`
is the entry point). The system `x⁺ = x + 1` from `{0}` against the unsafe set `[-0.5, 0.5]` starts
in an unsafe state and still gives `res = true` (run in MATLAB, see Details). On a violation l.
88 also indexes the struct `timePoint(1:i+1)`, which errors for `i ≥ 1`. Formalized in `ℝ¹` as the
loop of the printed path with a counterexample theorem.


**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): reach(nonlinearSysDT(@(x,u) x(1)+1+0*u(1),1,1,1),params,options,unsafe set [-0.5,0.5]) with R0={0} returns res = 1 (confirmed).