# contDynamics/@neurNetContrSys

CORA methods of `contDynamics/@neurNetContrSys/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NeurNetContrSys` (one class over every continuous-time plant, any `ContDynamics`), `NeurNetContrSysDT` (over every discrete-time plant, any `ContDynamicsDT`); reachability at `LinearSys` and `LinearSysDT` plants.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `display` | out-of-scope | n/a — plotting/display |  |
| `neurNetContrSys` | float | [`NeurNetContrSys`](../../../src/CORALean/ContDynamics/NeurNetContrSys/NeurNetContrSys.lean), [`NeurNetContrSys.augment`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/Augment.lean), [`NeurNetContrSys.augment_flow`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/AugmentFlow.lean) · float: [`NeurNetContrSys.augmentFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/AugmentFloat.lean), [`NeurNetContrSys.toRealMat_augmentFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ToRealMatAugmentFloat.lean) | route b — the structure is generic over the plant, a `LinearSys 𝕋` plant over `Scalar 𝕋`, computable, and the theorem is stated for it. CORA's `aux_computeProperties`: one class over every plant, any `ContDynamics` (`LinearSys`, `LinParamSys`, `NonlinearSys`, `NonlinParamSys`, `NonlinDASys`), the discrete-time plants (`LinearSysDT`, `NonlinearSysDT`, …) as `NeurNetContrSysDT` over `ContDynamicsDT`. A control period of a closed-loop run is by definition a run of the plant under the held input, and the system stores the sampling time `dt` as CORA's constructor does (`NeurNetContrSys.IsTrajectory` is the full run over `H` periods). The discrete-time structure has the same fields and argument order. Details below. |
| `reach` | float | [`NeurNetContrSys.reachWith`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachWith.lean), [`NeurNetContrSys.reachWith_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachWithOuter.lean), [`NeurNetContrSys.reach`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/Reach.lean), [`NeurNetContrSysDT.reach`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Operations/Reach.lean), [`NeurNetContrSys.reachSetExact`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Definitions/ReachSetExact.lean), [`NeurNetContrSys.reach_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachOuter.lean), [`NeurNetContrSysDT.reach_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Theorems/ReachOuter.lean), [`NeurNetContrSys.IsTrajectory.reachSetExact_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachSetExactOuter.lean), [`NeurNetContrSys.reachSetExact_subset_reach`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachSetExactSubsetReach.lean) · float: [`NeurNetContrSys.reachFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachFloat.lean), [`NeurNetContrSys.reachFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachFloatOuter.lean), [`NonlinearSys.FloatHessModel.reachClosedLoopFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachNonlinFloat.lean), [`NeurNetContrSys.joint`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/Joint.lean), [`NeurNetContrSys.reachClosedLoopFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachNonlinFloatOuter.lean), [`NeurNetContrSys.reachTreesFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachTreesFloat.lean), [`NeurNetContrSys.reachTreesFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachTreesFloatOuter.lean), [`NeurNetContrSys.reachPolyTreesFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachPolyTreesFloat.lean), [`NeurNetContrSys.reachPolyTreesFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachPolyTreesFloatOuter.lean) | `reachWith` is CORA's loop at any plant, the extended system's reachability an argument owing its enclosure (CORA's `aux_reachability`); `reach` is it at a linear plant, the period reached on the augmented system from `X × U`, `U`'s generators appended — the plain product — under the external inputs `U_ext` entering as `B_aug U_ext ⊕ [c; 0]` (`aux_augmentLinear`'s `B_ext`), the same at the discrete-time plant (`B_nn N(R) ⊕ B_ext U_ext ⊕ c`). CORA's `aux_appendU2X` also shares `X`'s generators with `U`'s, which needs an image that keeps them, more than `enclose` promises: the product here is the plain one, the sharing is the nonlinear closed loop's (see Details); cycle ends only. The float run takes the Taylor order as given and asks it admissible for the augmented matrix (a nonlinear plant: see Details); the `Reach` instance's union over it (`reachUnion`) is pending #1 |
| `simulate` | float | [`NeurNetContrSysDT.simulate_mem_reach`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Theorems/SimulateMemReach.lean) · float: [`NeurNetContrSysDT.simulateBox`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Operations/SimulateBoxFloat.lean), [`NeurNetContrSysDT.simulate_mem_simulateBox`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Theorems/SimulateMemSimulateBoxFloat.lean) | R-SIM — outer: the real closed-loop run lies in the float boxes (plant on the box, controller by `enclose`) from a point start |
| `verify` | float | [`NeurNetContrSys.reach`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/Reach.lean), [`NeurNetContrSys.holds_of_check`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/HoldsOfCheck.lean) · float: [`NeurNetContrSys.reachFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachFloat.lean), [`NeurNetContrSys.holds_of_checkFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/HoldsOfCheckFloat.lean), [`NeurNetContrSys.verifyFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/VerifyFloat.lean) | route a; the `VERIFIED` verdict only: a spec checked on the computed reach set holds; no simulation-based `VIOLATED` branch for the continuous plant. `verifyFloat`: CORA.cpp's verdict logic (violating run, confirmation, `splitR0` tree), the reach verdicts given |

## Details

**`neurNetContrSys` — the augmented system.** At a linear plant CORA's `aux_augmentLinear` gives `[A B_nn; 0 0]`, `[B_ext; 0]`, `[c; 0]` (`augment`), and `augment_flow` says that such a period, with the network's held output appended, is a run of `augment` under the external input.

**`neurNetContrSys` — the nonlinear plant.** `augmentNonlin` is CORA's `aux_computeProperties` at a
`nonlinearSys`, the network's output as further states of derivative zero, and `augmentNonlin_flow`
reads a period as a run of it. `reachClosedLoopFloat` is CORA's loop on zonotopes: the joint set
`[X.c; U.c]`, `[X.G 0; U.G]` (`appendU2X`), then one `linReachLoopFloat` per step size with the error
handed on inside the period and reset at its start, then the projection. The network is an argument
`jt`. `NeurNetContrSys.joint` is CORA's `evaluate_` and `aux_appendU2X` for a network, and
`reachClosedLoopFloat_outer` holds for it when the layers keep the generators of `X` in front of
their image (`Layer.Tracks`): the linear layer and the activation layers (ReLU, leaky ReLU,
sigmoid, tanh) do, by one lemma for every `Relaxation`, so the joint set holds `[x; π(x)]`
([`appendU2X_mem`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/AppendU2XMem.lean),
[`joint_mem`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/JointMem.lean)).

**`neurNetContrSys` — polynomial zonotopes.** `reachPolyTreesFloat` is the loop on them, the network at
order 1 with its errors as independent generators
([`ControlNet.enclosePoly`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ControlNetEnclosePoly.lean)),
the plant by `linReachPolyFloat` at tensor order 2 or 3, one step size per step of the period. It rests on
[`ControlNet.enclosePoly_tracks`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ControlNetEnclosePolyTracks.lean)
and [`PolyZonotope.appendImage_mem`](../../../src/CORALean/ContSet/PolyZonotope/Float/Theorems/AppendImageMem.lean),
and as `reachTreesFloat_outer` assumes nothing of supplied data. At tensor order 3 the cubic term is
bounded by the variation of the Hessian
([`abstrErrLinFloat`](../../../src/CORALean/ContDynamics/NonlinearSys/Operations/AbstrErrLinFloat.lean)),
not by CORA's third derivatives. CORA's `alg: poly` has no float loop here.

**`neurNetContrSys` — an advisory that chooses the network.** The discrete-time loop of CORA's
`example_neuralNet_reach_07_VCAS` is a script of its own there:
[`SwitchedNetLoop`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Definitions/SwitchedNetLoop.lean),
[`reachPolyFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Operations/SwitchedReachPolyFloat.lean),
[`reachPolyFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Theorems/SwitchedReachPolyFloatOuter.lean).

**`neurNetContrSys` — the loop on trees.**
[`reachTreesFloat`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/ReachTreesFloat.lean) runs
that loop on the plant's dynamics trees and a
[`ControlNet`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Definitions/ControlNet.lean) of linear, ReLU,
leaky-ReLU, sigmoid and tanh layers, what the oracle serves. Its theorem
[`reachTreesFloat_outer`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ReachTreesFloatOuter.lean)
assumes nothing of supplied data: every run is in the set of each step over it and at its end.

**`neurNetContrSys` — the time grid.** The step sizes of a period and of the rest of the horizon are given, and
taken if their exact sums are the period and the rest
([`Reach.periods`](../../../src/CORALean/ContDynamics/Reach/Operations/Periods.lean),
[`Reach.periods_spec`](../../../src/CORALean/ContDynamics/Reach/Theorems/PeriodsSpec.lean)): the doubles `0.1` and `0.01`
divide no horizon into equal steps, but differences of rounded multiples do. The guarantees hold on all of
`[0, tFinal]`, for the runs of
[`IsTrajectoryTo`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Definitions/IsTrajectoryTo.lean), whose last
period may be cut short; those over whole periods are among them
([`IsTrajectory.isTrajectoryTo`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/IsTrajectoryIsTrajectoryTo.lean)).

**`neurNetContrSys` — what that theorem rests on.** `Encloses` comes from the trees
([`augmentTree_eval`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/AugmentTreeEval.lean)), the
generators kept in front from the network
([`ControlNet.enclose_tracks`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/ControlNetEncloseTracks.lean)),
with one theorem per layer, as
[`linear_tracks`](../../../src/CORALean/NN/Layers/Theorems/LinearTracks.lean),
[`relu_tracks`](../../../src/CORALean/NN/Layers/Theorems/ReluTracks.lean),
[`sigmoidRegressionExact_tracks`](../../../src/CORALean/NN/Layers/Theorems/SigmoidRegressionExactTracks.lean),
[`tanhRegression_tracks`](../../../src/CORALean/NN/Layers/Theorems/TanhRegressionTracks.lean),
[`tanhSingh_tracks`](../../../src/CORALean/NN/Layers/Theorems/TanhSinghTracks.lean),
composed by [`comp_tracks`](../../../src/CORALean/NN/Layers/Theorems/CompTracks.lean).

**`neurNetContrSys` — the external inputs.** CORA's `n_ext` external inputs are modelled: the
network drives the first `m ≤ nrOfInputs` inputs, the remaining `nExt = nrOfInputs − m` range over
`U_ext` (CORA's `params.U` of the closed system) and the plant receives `U_nn × U_ext` (`inputSet`,
`input`). The network's output and the external input are told apart in the plant's input vector by
[`joinInput_inj`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/JoinInputInj.lean),
and `B` splits into CORA's `B(:, 1:m)` and `B(:, m+1:end)` by
[`mulVec_joinInput`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/MulVecJoinInput.lean).
With `nExt = 0`
([`NeurNetContrSys.ofFull`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Operations/Basic.lean))
the loop is the one in which the network drives every input,
[`NeurNetContrSys.ofFull_isTrajectory_iff`](../../../src/CORALean/ContDynamics/NeurNetContrSys/Theorems/OfFullIsTrajectoryIff.lean)
and
[`NeurNetContrSysDT.ofFull_isTrajectory_iff`](../../../src/CORALean/ContDynamics/NeurNetContrSysDT/Theorems/OfFullIsTrajectoryIff.lean)
(the plant is handed `{π(x(i dt))}` as input set where it was handed `univ`).

**`neurNetContrSys` — the dummy input and the disturbance.** CORA gives the closed system a dummy
zero input column when `n_ext = 0` (`max(1, …)`). CORALean's augmented system has `nExt` inputs,
none then — a zero column adds nothing to the reach set, so the dummy is not mirrored. The plant's
disturbance is the loop's, and at a linear plant, where CORA's loop drops `E` (and the output
equation), the reachability theorems take a disturbance `E` sends to `0`.
