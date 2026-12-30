# contDynamics/@linearSysDT

CORA methods of `contDynamics/@linearSysDT/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `LinearSysDT`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `computeGO` | float | [`LinearSysDT.computeGO`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ComputeGO.lean), [`LinearSysDT.computeGO_state`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ComputeGOState.lean), [`LinearSysDT.computeGO_output`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ComputeGOOutput.lean) · float: [`LinearSysDT.computeGOFloat`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ComputeGOFloat.lean), [`LinearSysDT.computeGOFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ComputeGOFloatOuter.lean), [`LinearSysDT.generalOutputFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/GeneralOutputFloatOuter.lean) | route a — outer: float `computeGOFloat` gives the parameters `A{k}`, `B{k,j}`, `C{k}`, `D{k,j}` as interval matrices (`Interval.matPow`, `Interval.matMul`, rounded outward) holding the real ones, an enclosure and not the identity below. Real side: exact: for every run, `x(k+1) = A{k} x(0) + ∑_j B{k,j} u(j)` and `y(k) = C{k} x(0) + ∑_j D{k,j} u(j)`. Real layer (`noncomputable`: real matrix powers). Time-invariant branch only, with the input in state coordinates (`B = 1`) and the output equation `OutputEq`; not kept: the time-varying branch, `F`, `E` (linearization error) and the reference signals |
| `confSynth_dyn` | out-of-scope | n/a — solver-dependent | result determined by `linprog`/`quadprog`; what every feasible point of the program guarantees is proved: its constraints hold iff the model is conformant ([`Conform.Plant.isConformant_iff_lp`](../../../src/CORALean/ContDynamics/Conform/Theorems/ConformantIffLp.lean)), its objectives are the interval- and Frobenius-norm costs ([`Conform.Plant.lpCost_eq`](../../../src/CORALean/ContDynamics/Conform/Theorems/LpCostEq.lean), [`Conform.Plant.qpCost_eq`](../../../src/CORALean/ContDynamics/Conform/Theorems/QpCostEq.lean)) |
| `confSynth_gray` | out-of-scope | n/a — solver-dependent | result determined by `fmincon` |
| `display` | out-of-scope | n/a — plotting/display |  |
| `executeObserver` | float | [`LinearSysDT.observeStripBased`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveStripBased.lean), [`LinearSysDT.observeStripBased_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObserveStripBasedOuter.lean), [`LinearSysDT.observePropagation`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObservePropagation.lean), [`LinearSysDT.observePropagation_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/ObservePropagationOuter.lean), [`LinearSysDT.observeInterval`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveInterval.lean), [`LinearSysDT.observeInterval_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/ObserveIntervalOuter.lean) · float: [`LinearSysDT.observePropagationFloat`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObservePropagationFloat.lean), [`LinearSysDT.observeIntervalFloat`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveIntervalFloat.lean), [`LinearSysDT.observePropagationFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObservePropagationFloatOuter.lean), [`LinearSysDT.observeIntervalFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObserveIntervalFloatOuter.lean) · ESO: [`LinearSysDT.observeEsoA`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveEsoA.lean), [`LinearSysDT.observeEsoA_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/ObserveEsoAOuter.lean), [`LinearSysDT.observeEsoB`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveEsoB.lean), [`LinearSysDT.observeEsoB_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/ObserveEsoBOuter.lean), [`LinearSysDT.observeEsoA1D`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveEsoA1D.lean), [`LinearSysDT.observeEsoA1D_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObserveEsoA1D.lean), [`LinearSysDT.observeEsoB1D`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ObserveEsoB1D.lean), [`LinearSysDT.observeEsoB1D_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObserveEsoB1D.lean), [`LinearSysDT.observeStripBasedCoraFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObserveStripBasedCoraFloatOuter.lean), [`LinearSysDT.observePropagationCoraFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObservePropagationCoraFloatOuter.lean), [`LinearSysDT.observeIntervalCoraFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObserveIntervalCoraFloatOuter.lean) · [`LinearSysDT.observeCznCoraFloat_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ObserveCznCoraFloatOuter.lean) | Covered: `CZN-A`, `CZN-B`, the estimators `FRad-A`, `FRad-B`, `PRad-A` to `PRad-D` and `VolMin-A` (`observe_stripBased`), the set-propagation estimators `FRad-C`, `PRad-E` and `Nom-G` at every gain (`observePropagation`), one step of `ESO-A` and `ESO-B` corrected in any dimension (`observeEsoA`, `observeEsoB`) and as CORA computes it for `n = 1` (`observeEsoA1D`, `observeEsoB1D`). The others are not covered. cora-issue — CORA's observers start the interval error set at `R0` instead of `R0 - center(R0)`, ignore `params.U`, the output offset, the state offset and an `E` or `F` other than the identity, and update the ellipsoidal ones with a shape that is too small; counterexample theorems for each are given ([`LinearSysDT.observeInterval_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObserveIntervalCora.lean)). Details below. ESO-C and ESO-D boxes are too small; several gain functions and `ROPO` crash or solve no feasible program |
| `falsify` | out-of-scope | n/a — solver-dependent | optimisation and wall-clock search for a falsifying trajectory |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `identify` | proved | [`LinearSysDT.identify`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/Identify.lean), [`LinearSysDT.identifyCandidate`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/IdentifyCandidate.lean), [`LinearSysDT.identifyCandidate_fit`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/IdentifyCandidateFit.lean), [`LinearSysDT.identify_le_candidate`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/IdentifyLeCandidate.lean), [`dmdCandidate_leastSquares`](../../../src/CORALean/Global/DmdCandidateLeastSquares.lean), [`LinearSysDT.ofABc`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/OfABc.lean) | partial: algorithm `dmd` only, real layer (`noncomputable`), not float. Returns the system, `linearSysDT(A, B, c, dt)` at the data's `dt` with CORA's defaults for the other matrices (`LinearSysDT.ofABc`), as `priv_identifyDMD` does. The SVD `X1 = V S Wᵀ` of the regressors `[x; 1; u]` is an argument (a factorization, not computed), and so is `computeError` (`err`, compared by `lt`); the data points come as `xNext`, whose interpolation to a uniform step and finite differences (`uniformTimeStepSize`, `getDataPoints`) are not modelled. `'opt'` (`fmincon`) is not formalized. Details below. |
| `isconform_dyn` | proved | [`Conform.Plant.IsConformant`](../../../src/CORALean/ContDynamics/Conform/Definitions/IsConformant.lean), [`Conform.Plant.isConformant_iff_lp`](../../../src/CORALean/ContDynamics/Conform/Theorems/ConformantIffLp.lean), [`Conform.Plant.isConformant_of_recording`](../../../src/CORALean/ContDynamics/Conform/Theorems/ConformantOfRecording.lean), [`LinearSysDT.IsConformDyn`](../../../src/CORALean/ContDynamics/LinearSysDT/Definitions/IsConformDyn.lean), [`LinearSysDT.conformReach`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ConformReach.lean), [`LinearSysDT.conformAdd`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ConformAdd.lean), [`LinearSysDT.nominalState`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/NominalState.lean), [`LinearSysDT.isConformDyn_of_model`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/IsConformDynOfModel.lean) | property method, proved as `isBounded` is: `IsConformDyn`/`IsConformant` is the specification CORA's LP decides, characterized by `isConformant_iff_lp` (iff) for the finite-horizon branch. exact for the finite-horizon branch: every deviation `y - y_*` (`priv_conform_unifyTrajectories`) inside the halfspaces of `C Aᵏ R₀ ⊕ ⨁_{i<k} C Aⁱ W ⊕ V` (`priv_conform_reachableHalfspaces`) at every step iff the model is reachset conformant — `isConformant_iff_lp` at stretch `1`, with the generators' cross-product normals, the generators spanning the output space. `E` and `F` are folded into `W` and `V` as the method does; the infinite-horizon branch is Liu et al.'s Cor. 1, sufficient (`isConformant_of_recording`). Real layer only, a specification over ℝ; also, per sample and with the system record's arguments explicit, `isConformDyn_of_model`: data produced by the model always passes |
| `linearARX` | proved | [`LinearARX.ofCharpoly`](../../../src/CORALean/ContDynamics/LinearARX/Operations/OfCharpoly.lean), [`LinearARX.ofCharpoly_step`](../../../src/CORALean/ContDynamics/LinearARX/Theorems/OfCharpolyStep.lean), [`LinearARX.ofObserver`](../../../src/CORALean/ContDynamics/LinearARX/Operations/OfObserver.lean), [`LinearARX.ofObserver_step`](../../../src/CORALean/ContDynamics/LinearARX/Theorems/OfObserverStep.lean) | both methods, real layer (`noncomputable`: real matrix powers and characteristic polynomial), not float. `'CH'` (`dim_x > 4`): with `poly(A) = [1, a₁, …, a_n]` from the characteristic polynomial, `Ā_i = −a_i I`, `B̄_i = ∑ⱼ₌₀ⁱ a_j CAB_{i−j}`, `p = n`, and every run of the state-space model satisfies the ARX recursion from `k = n` on (Cayley-Hamilton); CORA zeroes the coefficients below `1e4 eps`, exact here. `'M'`: with `(A + MC)^p = 0`, `Ā_i = −C(A + MC)^{i−1}M` and `B̄_i = C(A + MC)^{i−1}(B̃ + M D̃)`; CORA finds `M` and `p` by a symbolic `solve`, here `M` and `hM` are given. `B̃ = [B E_x 0]`, `D̃ = [D 0 E_y]` are CORA's augmented matrices, the arguments `Bu`, `Du`. The ARX recursion is an implication (every run satisfies it), not an equivalence of the two models |
| `linearSys` | proved | [`LinearSysDT.toLinearSys`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ToLinearSys.lean), [`LinearSysDT.discretize_toLinearSys`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/DiscretizeToLinearSys.lean), [`LinearSysDT.expIntegral_toLinearSys`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ExpIntegralToLinearSys.lean) | partial: the matrix-logarithm branch only, real layer (`noncomputable`: real matrix inverse), not float. `A = logm(A_d)/dt`, `X = linsolve(A_d − I, A X)` for `B`, `c`, `E`, `dt` the system's sampling time. `logm` is an argument `L` with `e^L = A_d` (Mathlib has no matrix logarithm; any real logarithm, the principal one included); `C`, `D`, `k`, `F` are carried over as CORA does. Theorems, both round trips: sampling the result at `dt` gives back `A_d` (`e^{dt A} = A_d`; `discretize` returns the canonical form, so the state matrix is what is compared), and for a regular `A_d − I`, `∫₀^Δt e^{Aσ}dσ` applied to the returned `B`, `c`, `E` is the given one. The fallback when `logm` is not real or `linsolve` fails (`fmincon` on a cost of the discretization, finite-difference gradient) is solver-dependent and not formalized |
| `linearSysDT` | float | [`LinearSysDT`](../../../src/CORALean/ContDynamics/LinearSysDT/LinearSysDT.lean), [`LinearSysDT.IsTrajectory.canonical`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/IsTrajectoryCanonical.lean), [`LinearSysDT.IsCanonicalTrajectory.isTrajectory_canonical`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/IsCanonicalTrajectoryIsTrajectoryCanonical.lean), [`LinearSysDT.toLinParam`](../../../src/CORALean/ContDynamics/LinParamSysDT/Operations/ToLinParam.lean), [`LinearSysDT.reach_eq_toLinParam`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/ReachEqToLinParam.lean) | route b — the structure carries CORA's full equation, `x(k+1) = A x(k) + B u(k) + c + E w(k)`, `y(k) = C x(k) + D u(k) + k + F v(k)` and CORA's sampling time `dt` (horizons and runs are counted in steps of it; `toLinearSys` reads it, `LinearSys.discretize` stores it), and reachability is stated for the canonical form (`IsCanonicalTrajectory`), to which `IsTrajectory.canonical` takes every run. Generic over `Scalar 𝕋` and the set operation classes, computable; run at `Dyadic` in `Examples/ReachFloat.lean` |
| `outputSet` | float | [`LinearSysDT.output_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/OutputOuter.lean), [`OutputEq.outputSet`](../../../src/CORALean/ContDynamics/OutputEq/Operations/OutputSet.lean) | route b — generic over `Scalar 𝕋` and the set operation classes, computable; run at `Dyadic` in `Examples/ReachFloat.lean` |
| `post` | float | [`LinearSysDT.reach_one_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ReachOneOuter.lean), [`LinearSysDT.reach`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/Reach.lean) | route b — generic over `Scalar 𝕋` and the set operation classes, computable; run at `Dyadic` in `Examples/ReachFloat.lean` |
| `reach` | float | [`LinearSysDT.reach`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/Reach.lean), [`LinearSysDT.reachOrders`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ReachOrders.lean), [`LinearSysDT.reachErrorReduced`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ReachErrorReduced.lean), [`LinearSysDT.reach_eq_toLinParam`](../../../src/CORALean/ContDynamics/LinParamSysDT/Theorems/ReachEqToLinParam.lean), [`LinearSysDT.reach_one_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ReachOneOuter.lean), [`LinearSysDT.reach_outer`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ReachOuter.lean), [`LinearSysDT.reach_outer_on`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ReachOuterOn.lean) · float: [`LinearSysDT.reachErrorFloat`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/ReachErrorFloat.lean), [`LinearSysDT.reach_float_subset_reachSetExact_add_error`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ReachFloatSubsetReachSetExactAddError.lean) | cora-issue — CORA's `@linearSysDT/reach.m` ignores the time-varying `B{i}` for `i ≥ 2` and returns the last output set without checking the specification; Formalized as the loop (`LinearSysDT.reachLTVCora`) with the counterexample on that run ([`LinearSysDT.reachLTVCora_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ReachLTVCora.lean)); Formalized in `ℝ¹` as the loop of the printed path with a counterexample theorem. ([`LinearSysDT.reachSpecCora_final_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/IsReachSpecCora.lean)). Details below. |
| `simulate` | float | [`LinearSysDT.simulate_mem_reach`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/SimulateMemReach.lean) · float: [`LinearSysDT.simulateBox`](../../../src/CORALean/ContDynamics/LinearSysDT/Operations/SimulateBoxFloat.lean), [`LinearSysDT.simulate_mem_simulateBox`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/SimulateMemSimulateBoxFloat.lean), [`LinearSysDT.mem_simulateFloat`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/MemSimulateFloat.lean) | R-SIM — outer: the real run lies in the float boxes of the step on `Interval.point` start and inputs, directed rounding |
| `simulateConstrained` | out-of-scope | n/a — random/sampling | draws `randPoint` of the noise sets and solves a `linprog` per step |

## Details

**`executeObserver` — cora-issue, the interval observer.** CORA's
`@linearSysDT/private/priv_observe_interval.m`, the interval observer behind `Hinf-G`, initialises
`x = center(params.R0)` and `R_x = params.R0` and returns `R{i+1} = x + box(R_x) + R_wv`. The error
`x_k - x̂_k` it bounds starts at `x_0 - center(R0)`, so `R_x` must start as `R0 - center(R0)`. For
`R0 = {1}` in `ℝ¹` the first returned box is `{2}`, which misses the initial state `1` (read from
the source, not run). Any `R0` off the origin is shifted by its center at every step, `R_x` being
mapped forward with it. Althoff's ARCH21 tool paper prints the same lines 1-2 in its Alg. 1. The
paper `priv_observe_HinfG` cites, Tang et al. 2019 (IEEE TAC 64(11)), starts the error set at
`⟨0, H₀⟩` in its Alg. 1 and is not the source (`LinearSysDT.intervalEstimate_outer`,
references/2019/tang-tac-interval-estimation.md). Formalized as CORA runs it, the enclosure
`LinearSysDT.observeInterval_outer` carrying the hypothesis `x_0 - center(R0) ∈ R0`, which holds for
every `x_0 ∈ R0` exactly when `R0` is centered at the origin, and the counterexample theorem.

**`executeObserver` — cora-issue, `ESO-A`.** CORA's `@linearSysDT/private/priv_observe_ESO_A.m`
predicts `Q_next = (1-p)^-1*A Q A' + (sigma_sq*p)^-1*W.Q` (Eq. 21 and 48 of Liu, Zhao and Wu, IET
CTA 2016) around `A c + B u`, updates with `intersectStrip(..., phi, y, sigma_sq, 'Gollamudi1996')`,
`phi = norm(params.V)`, and returns that ellipsoid as `R{k+1}`. Nothing rescales it, so the observer
inherits the update's division of the shape by `sigma_sq` (row [`ellipsoid`
`intersectStrip`](../contSet/ellipsoid.md)). On `x' = x + w`, `y = 2x + v` with `R0 = E(0, 10/3)`,
`W = E(0, 1/4)` and `V = E(0, 220²)`: `x₀ = 9/5`, a first measurement `y₁ = 2x₀` that leaves `R0`
and `sigma_sq = 0.3` unchanged (`0.3 + 3.6² ≤ 220`), `w = 1/2` and `y₂ = 17`. The step takes
`p = 1/3`, `λ = 1e-4`, `sigma_sq ≈ 5.81` and returns the center `51/2000` and the shape
`12500000/9713231`, which misses `x₁ = 23/10` (`(x₁ - c)²/Q ≈ 4.0`; read from the source, not run).
Dividing `W` by `sigma_sq` is also the step to Liu's level-`σ²` sets, which the Gollamudi update
(level `1`) does not use: in `ℝ¹` the predicted radius is `√(AQA) + √W/√sigma_sq`, short of the
radius `√(AQA) + √W` of `A R ⊕ W` once `sigma_sq > 1`.

**`executeObserver` — cora-issue, `ESO-A`, continued.** Formalized: one step for `n = 1` as the code
computes it (`λ = min(1e-4, ν)` included) with the counterexample, and corrected in any dimension at
the level `1` (prediction `(1-p)⁻¹ A Q Aᵀ + p⁻¹ W` at any `p ∈ (0, 1)`, then the corrected
`Ellipsoid.intersectStripGollamudi` at any `λ ∈ [0, 1)`) with the enclosure
`LinearSysDT.observeEsoA_outer`.

**`executeObserver` — cora-issue, `ESO-B`.** CORA's `@linearSysDT/private/priv_observe_ESO_B.m`
makes the same prediction and updates with `intersectStrip(..., sys, y, sigma_sq, 'Liu2016')`,
`sys.V = V.Q`, `sys.bar_V = chol(inv(V.Q))`, returning the ellipsoid as `R{k+1}`. Nothing rescales
it, so the observer inherits the update's shape, `(1-λ)²` times the fused one (row [`ellipsoid`
`intersectStrip`](../contSet/ellipsoid.md)). On `x' = x + w`, `y = x + v` with `R0 = E(0, 5/6)`,
`W = E(0, 1/100)` and `V = E(0, 9)`: `x₀ = -9/10`, a first measurement `y₁ = 0` that leaves `R0` and
`sigma_sq = 0.3` unchanged (`0.3 ≤ 1`), `w = -1/10` and `y₂ = 6/5`. The step takes `p = 1/6`,
`λ = 3/5` and returns the center `1/5`, the shape `2/5` and `sigma_sq = 16/25`, which misses
`x₁ = -1` (`(x₁ - c)²/Q = 18/5`), also as the level-`sigma_sq` set. With the shape `(1-λ)⁻²` times
larger that set holds `x₁` (read from the source, not run). The observer also starts the update's
level at `sigma_sq = 0.3` for `R0`, whose points are at level `1`.

**`executeObserver` — cora-issue, `ESO-B`, continued.** Formalized: one step for `n = 1` as the code
computes it (`λ` of Thm. 3 included) with the counterexample, and corrected in any dimension at the
level `1` (prediction `(1-p)⁻¹ A Q Aᵀ + p⁻¹ W` at any `p ∈ (0, 1)`, then the corrected
`Ellipsoid.intersectStripLiu` at `σ²_prev = 1` and any `λ ∈ (0, 1)`) with the enclosure
`LinearSysDT.observeEsoB_outer`.

**`executeObserver` — cora-issue, `PRad-D`.** CORA's
`@linearSysDT/private/priv_observe_gain_PRadD.m` computes the gain of `PRad-D` under the constraint
`SM2 <= 0` with `SM2 = [eye(n) ⋆; gamma*P P]`, Eq. 20 of Wang, Wang, Puig and Cembrano (IEEE TAC 2019) as printed. No `P`, `gamma` satisfy it: the form at `(e₁, 0)` is `1` (read from the source,
not run). So every step of the bisection on `gamma` is infeasible and the gain is read from an
infeasible solve. The enclosure does not depend on the gain (`observe_stripBased` holds at every
gain). The paper's proof derives Eq. 20 from `I - γ²P ≼ 0`, which is the condition to impose.
Formalized: the infeasibility, and the paper's corrected Thm. 2 under `I ≼ γ²P`.

**`executeObserver` — cora-issue, `PRad-E`.** CORA's
`@linearSysDT/private/priv_observe_gain_PRadE.m` computes the gain of `PRad-E` from Eq. 17 of Wang,
Zhou, Puig, Cembrano and Wang (CCC 2017), with `E = generators(W)` for `D_xH_w`, `F = generators(V)`
for `D_yH_v` and `Y` for `W`, but sets the block `SM(3,4) = sys.F*Y'`, i.e. `D_yH_v Wᵀ`, where Eq.
17 has `H_vᵀD_yᵀWᵀ` (MATLAB accepts the product only when `F` is square). With `n_x = 1`, two
outputs, no disturbance, `A = C = 0`, `F = [1 1/2; 0 1]`, `P = 9/10`, `Y = [0 1]` and `γ = 1/2`,
CORA's matrix is negative definite and Eq. 17 is not: at the gain `L = P⁻¹Y` the step bound Eq. 17
guarantees fails at `s₂ = (-1/2, 1)` (`10/9 > 1`), so a gain CORA accepts need not make the P-radius
contract as the paper designs it to. Its bisection on `γ` (named `beta_tst`) also runs the wrong
way: an infeasible `γ` lowers the upper bound, though Eq. 17 only gets harder as `γ` falls, so the
search ends at `γ` near `0` with the gain read from an infeasible solve, or near `1` (read from the
source, not run). The enclosure does not depend on the gain (`faultObserve_outer`,
`observePropagation`). Formalized: Eq. 17, what it gives, and the instance where CORA's matrix holds
and Eq. 17 does not.

**`executeObserver` — the corrected observers.** Corrected at the level `1` (prediction
`(1-p)⁻¹ A Q Aᵀ + p⁻¹ W` without `sigma_sq`, the corrected updates) a step encloses the true state.

**`executeObserver` — float layer.** the strip-based observer with intersection types 1 and 2 at
every gain (`observeStripBased`, generic over the scalar and the set classes, at `Float.Zonotope`),
the set-propagation observer (`observePropagationFloat`) and the interval observer
(`observeIntervalFloat`, whose nominal estimate is a box since `A x + B u + L (y - C x)` is not
exact at a float), each in directed rounding with an outer theorem. The interval observer is
enclosed under `x0 - center(R0) ∈ R0`, as at ℝ.

**`executeObserver` — cora-issue, `params.U`.** `observe` validates `params.U`
(`config_contDynamics_observe.m`, l. 40), and `postProcessing.m` skips the split of `u` into `U` and
`uTransVec` for `observe` (l. 53). So `params.U` reaches `executeObserver`, where no observer reads
it. The strip-based ones (`FRad-A`, `FRad-B`, `PRad-A` to `PRad-D`, `VolMin-A`, `VolMin-B`) predict
with `post(sys, Rnext, params.uTransVec(:,k))` (`observe_stripBased.m`, l. 61). `linearSysDT/post`
adds `B*u + c`, and `nonlinearSysDT/post` sets `params.U` to the origin (l. 34). The others predict
with `B*params.uTransVec(:,k)` alone: `priv_observe_intersectionFree.m` (l. 53, behind `PRad-E` and
`Nom-G`), `intersectionFreeAdaptive` (l. 68, `FRad-C`), `interval` (l. 62, `Hinf-G`), `CZN_A` (l.
54), `CZN_B` (l. 76), `ROPO` (l. 55), `ESO_A` (l. 73), `ESO_B` (l. 68), `ESO_C` (l. 68) and `ESO_D`
(l. 69). An input that leaves `params.u` by a point of `U`, as `reach` allows, can leave the
estimate: on `x' = x + u`, `y = x` with `R0 = W = V = {0}`, `params.u = 0` and `U = [-1, 1]`, the
input `1` gives `x₁ = 1` and the next set of `PRad-E`/`Nom-G`/`FRad-C` is `{0}` at every gain (read
from the source, not run). The config file's history says `U` was removed in 2021. It is still
accepted.

**`executeObserver` — cora-issue, the output offset.** `linearSysDT` documents
`y(k) = C x(k) + D u(k) + k + F v(k)` and its `simulate` adds `D u` and `k`, but every observer
reads `y` as `C x` plus noise. The strips `|C_i x - y_i| ≤ σ_i` are built so in
`priv_observe_intersectionMethod_I.m` (l. 50), `_II` (l. 45) for the strip-based estimators, `ESO_A`
(l. 61, 82), `ESO_B` (l. 56, 76), `CZN_B` (l. 67, 89) and `ROPO` (l. 61-62). The set `y - V` is met
through `C` in `CZN_A` (l. 45, 58). The corrections `L y` and `L (y - C x)` are built so in
`intersectionFree` (l. 54), `intersectionFreeAdaptive` (l. 69), `interval` (l. 63), `ESO_C` (l. 68)
and `ESO_D` (l. 69). With `C = 1`, `k = 1`, `R0 = [-1, 1]`, `V = [-0.1, 0.1]`, `x₀ = 0`: `y₀ = 1`
and `CZN-A`'s first set `[0.9, 1]` misses `x₀`, no gain involved. With `R0 = W = V = {0}` the next
set of `PRad-E`/`Nom-G`/`FRad-C` is `{L}`, which misses `x₁ = 0` at every gain `L ≠ 0` (read from
the source, not run). The strip-based estimators meet the same wrong strip at a gain, so whether
they miss depends on the gain.

**`executeObserver` — cora-issue, the state offset.** `linearSysDT` documents
`x(k+1) = A x(k) + B u(k) + c + E w(k)`. `post` (behind the strip-based and ellipsoidal estimators),
`ROPO` (l. 57), `ESO_C` (l. 68) and `ESO_D` (l. 69) add `c`, but `priv_observe_intersectionFree.m`
(l. 53-54, `PRad-E`, `Nom-G`), `intersectionFreeAdaptive` (l. 68-69, `FRad-C`), `interval` (l.
62-63, `Hinf-G`), `CZN_A` (l. 54) and `CZN_B` (l. 76) propagate without it. On `x' = x + 1`, `y = x`
with `R0 = W = V = {0}`: `x₁ = 1` and the next set of `PRad-E`/`Nom-G`/`FRad-C` is `{0}` at every
gain (read from the source, not run).

**`executeObserver` — cora-issue, `E` and `F`.** `linearSysDT` documents `x(k+1) = … + E w(k)`,
`y(k) = … + F v(k)` with `w ∈ params.W`, `v ∈ params.V`: `checkDynParameterParams` requires
`dim(params.W)` to be the column count of `E` and `dim(params.V)` that of `F`, `simulate` adds `E w`
and `F v`, and CORA's examples set `E = eye(dim(params.W))`, `F = eye(dim(params.V))`. The observers
add `params.W` in `observe_stripBased.m` (l. 63), `intersectionFree` (l. 54),
`intersectionFreeAdaptive` (l. 69), `interval` (l. 48), `CZN_A` (l. 54), `CZN_B` (l. 76) and `ROPO`
(l. 55). They take strips of half-width `supremum(abs(interval(params.V)))` (`observe_stripBased.m`,
l. 44), and the gains read `generators(params.W)` and `generators(params.V)` as `E` and `F`. A
square `E` or `F` other than the identity is silently ignored. On `x' = x + 2w`, `y = x`,
`W = [-1, 1]`, `R0 = V = {0}`: `w = 1` gives `x₁ = 2` and the next set of `PRad-E`/`Nom-G`/`FRad-C`
is `[-1, 1]` at every gain and positive order (read from the source, not run).

**`executeObserver` — the witnesses.**
([`LinearSysDT.observeInterval_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObserveIntervalCora.lean),
[`LinearSysDT.radiusLmi_infeasible`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/RadiusLmiInfeasible.lean),
[`Zonotope.intersectDescriptorHd_pRadius_le`](../../../src/CORALean/ContSet/Zonotope/Real/Theorems/IntersectDescriptorHdPRadiusLe.lean),
[`LinearSysDT.IsFaultRadiusLmi`](../../../src/CORALean/ContDynamics/LinearSysDT/Definitions/IsFaultRadiusLmi.lean),
[`LinearSysDT.quadForm_le_of_isFaultRadiusLmi`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/Real/QuadFormLeOfFaultRadiusLmi.lean),
[`LinearSysDT.faultRadiusLmi_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/FaultRadiusLmiCora.lean)).

**`executeObserver` — the witnesses, continued.**
([`LinearSysDT.observePropagation_input_set_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObservePropagationInputSet.lean),
[`LinearSysDT.observePropagation_output_offset_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObservePropagationOutputOffset.lean),
[`LinearSysDT.observeCznA_output_offset_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObserveCznAOutputOffset.lean),
[`LinearSysDT.observePropagation_state_offset_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObservePropagationStateOffset.lean),
[`LinearSysDT.observePropagation_dist_matrix_counterexample`](../../../src/CORALean/ContDynamics/LinearSysDT/Counterexamples/Real/ObservePropagationDistMatrix.lean)).

**`identify` — guarantees.** Guarantees, both about the data and not the dynamics: if the data obeys
`x(k+1) = A' x + B' u + c'` for some `(A', B', c')`, the blocks of the full-rank candidate reproduce
`xNext` at every point exactly. And the system returned has `err` no larger than any rank's
candidate. And the full-rank candidate `X2 W S⁻¹ Vᵀ` is a least-squares fit of `X2 ≈ M X1` for any
data, consistent or not (`dmdCandidate_leastSquares`). No claim for the rank-reduced candidates, or
that a small `err` means a good model.

**`identify` — the `'dmd'` fit.** The `'dmd'` fit is the stacked-snapshot candidate of [Proctor et
al. 2016](../../2016/proctor-siads-dmd-control.md) (`Eq. 26`, `Eq. 28`: one SVD of the regressors,
the state and input blocks read off), with a constant `1` in the regressor for the offset `c` the
paper does not have. The paper's output SVD and reduced-order model are not part of `identify`. Its
full-rank properties, including `Ā = X' X†` (`dmdCandidate_eq_mul_pinv`), are on that page.

**`reach` — cora-issue, time-varying input matrices.** The constructor of `linearSysDT` accepts
cells `A`, `B`, `C`, `D` (a time-varying system, `c`, `k`, `E`, `F` left empty), and CORA's
`simulate` steps `x(i+1) = A{i} x(i) + B{i} u(i)` (l. 118). `@linearSysDT/reach.m` steps
`Rnext.tp = A{i}*Rnext.tp + Uadd + c + W` (l. 96-97) with `Uadd = B{1}*(U + uTrans)` built once
before the loop (l. 75-76) and rebuilt only `if isfield(params,'uTransVec')`, after pass `i` as
`B{i}*(U + uTransVec(:,i+1))` (l. 140-145) for pass `i + 1`: without an input trajectory every
`B{i}`, `i ≥ 2`, is ignored, with one each pass reads the previous `B`. For `A{i} = 1`,
`B = {0, 1, 1}`, `C{i} = 1`, `D{i} = 0`, `dt = 1`, `R0 = {0}`, `tFinal = 2` and the input `1`
(`U = {1}`, or a `uTransVec` of `1`s) the run is `0, 0, 1` and CORA's step-`2` set `{0}`. The last
output set, `Rout{end}`, likewise reads `C{steps}` and `D{steps}` where `simulate` uses
`C{steps+1}`, `D{steps+1}` (not formalized). (run in MATLAB, see Details).

**`reach` — cora-issue, the last output set.** CORA's `@linearSysDT/reach.m` checks the
specification on `Rout{i}`, the output set at the beginning of step `i`, inside `for i = 1:steps`
(l. 85, check l. 129). The last output set `Rout{end}` (time `tFinal`) is computed after the loop
(l. 152) and returned unchecked, and nothing else checks it, so a specification violated only at
`tFinal` gives `res = true`: `x⁺ = x + 1` from `{0}` with `dt = tFinal = 1` against the unsafe set
`[0.5, 1.5]` reaches the unsafe state `1` (run in MATLAB, see Details).

**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): reach(linearSysDT({1,1,1},{0,1,1},[],{1,1,1},{0,0,0},1),...) with R0={0}, U={1}, tFinal=2 has time-point sets [0,0], [0,0], [0,0], x(2)=1 under u=1 is missed (confirmed).

**`executeObserver` — what the observers read.** Every observer reads `A`, `B`, `C` off the system,
and the strip-based and ellipsoidal ones also `c`, as CORA's `post` adds it. The gain `L`
(`options.L`, or the gain function) is an argument, as in CORA.


**`executeObserver` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`executeObserver` — cora-issue, `ESO-C` and `ESO-D`.** CORA's `@linearSysDT/private/priv_observe_ESO_C.m` and `_ESO_D.m` take the box of the ellipsoid `e' P e <= c` with the radii `diag((P/c)^-0.5)`, the diagonal of a matrix root. They are at most `sqrt(diag(inv(P)) c)`, the radii of the ellipsoid, and smaller unless `P` is diagonal, so the estimate need not hold the state. The gain functions use the shape matrices of `W` and `V` as `E` and `F` instead of their roots, and `min(eigs(Q,P))` sees the 6 largest eigenvalues only (read from the source). `priv_observe_gain_ESO_C.m` calls `chi2inv(p,dim)` with an undefined `dim`, and its matrix inequality has `A` where the closed loop belongs (read from the source). No Lean witness, the program of the gain is outside the model.

**`executeObserver` — cora-issue, the gain functions.** `PRadA` writes the read-only property `C`. `PRadB`, `PRadC` and `PRadE` count every answer but "infeasible" as feasible; `PRadC` maximizes `trace(P)` of a homogeneous program, which is unbounded. `HinfG` takes the number of noise inputs from the rows of `F`, not its columns. `executeObserver` passes `ROPO` three arguments, its function takes two. The observations are with SDPT3.

**`executeObserver` — MATLAB run, solver parts.** MATLAB R2024b, CORA v2026.1.0 (904a444), on
`vehicleModel_dim2` with SDPT3 (confirmed). With `W = ellipsoid(diag([0.04 0.01]))`,
`V = ellipsoid(0.01)` and the `P` of `priv_observe_gain_ESO_D`, CORA's radii per unit of `c` are
(0.26356, 0.21863). Those of its ellipsoid are (0.26682, 0.22255). `priv_observe_gain_ESO_C` errors:
Unrecognized function or variable 'dim'. `priv_observe_gain_PRadA` errors: Unable to set the read-only
property `C`. All 7 programs of `PRad-C` are unbounded. All 14 programs of `PRad-D` are infeasible, and
a gain is returned. All 7 programs of `PRad-B` and of `PRad-E` are solved, so both bisections end at a
rate near 1. `priv_observe_gain_HinfG` with `F = [0.1 0.05]` errors: Dimensions of arrays being
concatenated are not consistent. `priv_observe_ROPO` errors: Too many input arguments.

**`isconform_dyn` — CORA.cpp's checked verdict.** A measurement is accepted only with factors of the sets whose run ends at it, over the rationals:
[`LinearSysDT.conformCertified_sound`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/ConformCertifiedSound.lean).

**`falsify` — CORA.cpp's checked run.** The run is computed over the rationals and its output violates the specification:
[`LinearSysDT.falsifyExact_sound`](../../../src/CORALean/ContDynamics/LinearSysDT/Theorems/FalsifyExactSound.lean).

**`confSynth_dyn`, `confSynth_gray` — CORA.cpp's checked sets.** The synthesized sets are returned only if every measurement is proved conformant with them, by `LinearSysDT.conformCertified_sound` as for `isconform_dyn`.
