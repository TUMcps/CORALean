# contDynamics/@linProbSys

CORA methods of `contDynamics/@linProbSys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** [`LinProbSys`](../../../src/CORALean/ContDynamics/LinProbSys/LinProbSys.lean) (the runs at the real layer, the steps in floats).

| Method | State | In CORALean | Note |
|---|---|---|---|
| `display` | out-of-scope | n/a — plotting/display |  |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `getfcn` | out-of-scope | n/a — matlab-runtime |  |
| `initReach` | float | [`LinProbSys.probStepFloat`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/ProbStepFloat.lean), [`LinProbSys.probStepFloat_outer`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/ProbStepFloatOuter.lean), [`LinProbSys.initReach`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/InitReach.lean), [`LinProbSys.reachCovCora_lt_counterexample`](../../../src/CORALean/ContDynamics/LinProbSys/Counterexamples/ReachCovCora.lean), [`LinProbSys.reachCovCora`](../../../src/CORALean/ContDynamics/LinProbSys/Counterexamples/ReachCovCora.lean), [`LinProbSys.inputCov`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/InputCov.lean), [`LinProbSys.inputCov_eq_noiseCovariance`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InputCovEq.lean), [`LinProbSys.initReach_cov`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InitReachInputCov.lean), [`LinProbSys.initReach_post_cov`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InitReachPostCov.lean), [`LinProbSys.initReach_ti_outer`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InitReachTiOuter.lean), [`LinProbSys.initReach_tp_outer`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InitReachTpOuter.lean), [`LinProbSys.IsTrajectory.initReach_tp_mean`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryInitReachTpMean.lean), [`LinProbSys.IsTrajectory.initReach_ti_mean`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryInitReachTiMean.lean), [`LinProbSys.IsTrajectory.initReach_tp_prob`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryInitReachTpProb.lean) | CORALean's `initReach` uses the corrected sign, `Σ_ij = D_ij/(λ_i + λ_j) (e^{(λ_i+λ_j) r} − 1)` (`D_ij r` at `λ_i + λ_j = 0`, where CORA divides by zero), and is otherwise CORA's line by line, `priv_pexpm`/`priv_tie`/the Taylor input solution being `LinearSys`'s `correctionMatrix` and `inputSolution`. CORA.cpp's step is the one in floats (Details). cora-issue — CORA's `@linProbSys/private/priv_inputSolution.m` prints the covariance of the input solution for the drift `−A`, so the probabilistic zonotope is too narrow for an unstable `A` and too wide for a stable one ([`LinProbSys.initReachCov`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/InitReachCov.lean), [`LinProbSys.initReachCov_lt_noiseCovariance`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/InitReachCovLt.lean), [`LinProbSys.post_cov`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/PostCov.lean)). For a singular `A`, `inv(A)` (l. 61) makes the input solution not finite, and the call errors (run in MATLAB). Details below. |
| `linProbSys` | proved | [`LinProbSys`](../../../src/CORALean/ContDynamics/LinProbSys/LinProbSys.lean), [`LinProbSys.IsTrajectory`](../../../src/CORALean/ContDynamics/LinProbSys/LinProbSys.lean), [`noiseCovariance_add`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/NoiseCovarianceAdd.lean), [`LinProbSys.IsTrajectory.integral_eq`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryIntegral.lean), [`LinProbSys.IsTrajectory.covariance_eq`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryCovariance.lean), [`LinProbSys.IsTrajectory.zonotope_prob`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryZonotopeProb.lean) | real layer only (a Gaussian process has no float counterpart). The system is the matrices `A`, `B`, `C` (`C` square, as `inputArgsCheck` asks). A run, `IsTrajectory`, is given by its law: at every time `t ≥ 0` the state is `N(e^{At} x₀ + ∫₀ᵗ e^{A(t−s)} B u(s) ds, Σ_s(t))`, `Σ_s(t) = noiseCovariance A C t` (`LinearSys`), from a point `x₀` as `simulate` starts, the law of the solution by [the ECC paper's Eq. 2](../../2009/althoff-ecc-enclosing-hulls.md). That is a definition, not a theorem: Mathlib has Brownian motion (`IsBrownianReal`) but neither its existence nor a stochastic integral, so the solution driven by a Brownian motion is not defined. Read off it: the mean and the covariance `Σ_s(t)` of a run, and that a run is in the `γ`-confidence set of `(Z, Σ_s(t))` with probability at least `P[−γ ≤ N(0, 1) ≤ γ]ⁿ` whenever its mean is in `Z`. Details below. |
| `plot` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `@linProbSys/plot.m` (l. 61) reads `obj.reachSet`, which no `linProbSys` has, so every call fails. No Lean witness, plotting is outside the model (run in MATLAB, see Details) |
| `post` | float | [`LinProbSys.probStepFloat`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/ProbStepFloat.lean), [`LinProbSys.probStepFloat_outer`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/ProbStepFloatOuter.lean), [`LinProbSys.post`](../../../src/CORALean/ContDynamics/LinProbSys/Operations/Post.lean), [`LinProbSys.post_cov`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/PostCov.lean), [`LinProbSys.IsTrajectory.initReach_post_cov`](../../../src/CORALean/ContDynamics/LinProbSys/Theorems/IsTrajectoryInitReachPostCov.lean) | CORA.cpp's step is the one in floats, the same as `initReach`'s (Details). CORA's loop at the reals: the covariance, exact. `post` carries `Rhom`, `Rpar_det`, `Raux_det` by `eAt` (and the box of `Raux_det` onto `Rpar_det`) and `Rpar_prob` by `eAt Rpar_prob + pRinput`; with `pRinput` the covariance of one step and `Rpar_prob` that of `T`, the returned one, and the time-interval set's, is the noise covariance of `Δt + T`. The sets `Rhom`, `Rpar_det`, `Raux_det` and the means have no theorem there. CORA's `initReach` gives a `pRinput` of the wrong covariance; CORALean's `LinProbSys.initReach` (sign corrected) meets both hypotheses of `post_cov` (`LinProbSys.initReach_post_cov`), and the covariance after `k` steps is that of every run (`LinProbSys.IsTrajectory`) at `r + kr` (`LinProbSys.IsTrajectory.initReach_post_cov`) |
| `simulate` | out-of-scope | n/a — random/sampling | draws `mvnrnd(mu,Sigma)` as the noise input at every step. cora-issue — CORA's `@linProbSys/simulate.m` (l. 70-71) does not multiply the input by `B` and uses `inv(obj.A)`, which gives `NaN` for a singular `A`. No Lean witness, simulation is outside the model (run in MATLAB, see Details) |

## Details

**`initReach` — cora-issue account.** CORA's `@linProbSys/private/priv_inputSolution.m` builds the
covariance of the probabilistic input solution over one step as `V Σ Vᵀ` with
`Σ_ij = D_ij/(λ_i+λ_j)·(1 − e^{−(λ_i+λ_j)r})`, `D = (V⁻¹C)(V⁻¹C)ᵀ`, the form
[Althoff-Stursberg-Buss, ECC 2009](../../2009/althoff-ecc-enclosing-hulls.md) prints for
`ẋ = Ax + u + Cξ`. The covariance of that process is `D_ij/(λ_i+λ_j)·(e^{(λ_i+λ_j)r} − 1)`: the
printed one is for the drift `−A`. In `ℝ¹` with `A = C = r = 1` CORA's `Sigma` is
`(1 − e⁻²)/2 ≈ 0.43`, the true variance `(e² − 1)/2 ≈ 3.19` (read from the source; the
formula is [the ECC finding](../../2009/althoff-ecc-enclosing-hulls.md) itself). For an unstable `A`
the probabilistic zonotope of `initReach` and `post` is too narrow. For a stable `A` it is too wide,
and grows without bound where the true one converges. `post`'s recursion `eAt Σ eAtᵀ + Σ₁` is exact,
and so is the covariance it gives from a correct `Σ₁`. The wrong `Σ₁` is not a one-off:
`@contDynamics/reach.m` takes `pRinput` from `initReach` once and `post` adds it at every step, so
for `A = C = r = 1` the covariance CORA carries is strictly below the true `(e^{2k} − 1)/2` after
every `k ≥ 1` steps (read from the source, not run).

**`initReach` — cora-issue account, continued.** The theorems are at a diagonal `A`.
`LinProbSys.initReachCov` is that at a diagonal `A` and is below the true covariance `(e² − 1)/2` at
`A = C = r = 1` (`LinProbSys.initReachCov_lt_noiseCovariance`). It propagates through
`reach`/`post`: `reach` computes `pRinput` once and `post` adds it every step to `eAt Σ eAtᵀ`, so
the covariance CORA carries (`LinProbSys.reachCovCora`: `post` iterated from a state of covariance
`0`, as `initReach` leaves it) stays below the true `Σ_s(kr)` for every `k ≥ 1`. Lean witness
`LinProbSys.reachCovCora_lt_counterexample` at `A = C = r = 1` (`reach` and `post` read from the
source, not run).

**`initReach`, `post` — in floats.** `LinProbSys.probStepFloat` is CORA.cpp's step, the same for both: the
means by one step of the proven linear reach, the noise covariance `Σ_s(r)` from one exponential of
`[-A CCᵀ; 0 Aᵀ] r` as an interval matrix (Van Loan's method, `exp_vanLoan`,
`LinProbSys.mem_noiseCovarianceFloat`), and as the covariance a matrix above every symmetric one of the box
(`Interval.loewnerUpper_posSemidef`). `probStepFloat_outer` starts from a law `N(μ, S₀)`, `μ` in the means
and `S₀` below the covariance, under any measurable input of the set. At the end the mean lies in the means and
the covariance is below that of the step, so that the next step may start there. At every time of the step the
`γ` ellipsoid of the law lies in the one of the reply, stated by the support functions.

**`initReach` — what is proved over the reals.** Proved: for `A = V diag(λ) V⁻¹` (`V` invertible, real eigenvalues,
given as `eig`'s output) `pRinput`'s covariance is the noise covariance `Σ_s(r)` exactly and the
`Rpar_prob` handed to `post` has covariance `0 = Σ_s(0)`, so after `k` `post` steps it is `Σ_s(kr)`
and the next time-interval set's `Σ_s(r + kr)`. And the means are enclosed: for `x₀ ∈ Rinit`'s mean
set, `t ∈ [0, r]` and any measurable input in `B U`,
`e^{At} x₀ + ∫₀ᵗ e^{Aσ}dσ B uTrans + ∫₀ᵗ e^{A(t−s)} u(s) ds` is in `Rfirst.ti`'s set (and at `t = r`
in `Rfirst.tp`'s), for `A` invertible, Taylor order `≥ 2` with `‖Ar‖_∞/(η + 2) < 1`, `0 ∈ U`, and
`B uTrans = 0` whenever `originContained`. For a run (`LinProbSys.IsTrajectory`, given by the law of
the solution) from a point of `Rinit`'s mean set under inputs in `U + uTrans`, the expectation of
the state is in `Rfirst.ti`'s set at every `t ∈ [0, r]` and in `Rfirst.tp`'s at `r`, under the same
hypotheses. And with `A` also given as its eigendecomposition and `gamma > 0`, the state at `r` is
in `Rfirst.tp`'s set with probability at least `P[−γ ≤ N(0, 1) ≤ γ]ⁿ = erf(γ/√2)ⁿ`, the bound [the
ECC paper](../../2009/althoff-ecc-enclosing-hulls.md) gives its confidence sets.

**`initReach` — what is proved, continued.** The same for `Rfirst.ti` is not proved: at `t < r` the
state's covariance `Σ_s(t)` is only below the `Σ_s(r)` the set is built from (Loewner order), and
that a Gaussian of smaller covariance puts more mass on the symmetric convex confidence set is
Anderson's inequality, absent from Mathlib. `options.Rhom` is passed on as a set, as `post` carries
it, dropping the covariance `enclose` gives it (none for a deterministic `Rinit`).

**`initReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for x' = x + w, one step of 1 from 0, the time-point set is [-1.315, 1.315], two standard deviations of CORA's variance, while two exact ones are 3.5746. For A = 0, reach errors: Wrong value for the first input argument (numeric, finite) (confirmed).

**`linProbSys` — the theorem.** The theorem is that covariance over two steps,
`Σ(s + t) = e^{As} Σ(t) e^{Aᵀs} + Σ(s)`, exact, entry by entry.

**`simulate` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for x' = -x + 2u with u = 1 and no noise, x(10) = 1, exact 2; for x' = u (A = 0), x(1) = NaN, exact 1 (confirmed).

**`plot` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): plot(linProbSys(-eye(2),[1;1],eye(2))) errors: Unrecognized method, property, or field 'reachSet' (confirmed).
