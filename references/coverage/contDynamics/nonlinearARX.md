# contDynamics/@nonlinearARX

CORA methods of `contDynamics/@nonlinearARX/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NonlinearARX`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `computeGO` | float | [`NonlinearARX.computeGO`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/ComputeGO.lean), [`NonlinearARX.computeGO_output`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/ComputeGOOutput.lean), [`NonlinearARX.outputSel_mulVec`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/OutputSelMulVec.lean), [`NonlinearSysDT.computeGO`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/ComputeGO.lean) · float: [`NonlinearARX.computeGOFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/ComputeGOFloat.lean), [`NonlinearARX.computeGOFloat_outer`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/ComputeGOFloatOuter.lean), [`NonlinearARX.FloatJacModel.toNonlinearSysDTFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/FloatJacModelToNonlinearSysDTFloat.lean), [`NonlinearARX.FloatJacModel.Encloses.toNonlinearSysDTFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/FloatJacModelEnclosesToNonlinearSysDTFloat.lean), [`NonlinearARX.generalOutputDynExpr_outer`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/GeneralOutputDynExprOuter.lean) | Real side: exact, an identity and not an enclosure. For every run `y`, `u` of the ARX system and `0 < p`, `y(k) - y_ref(k) = C{k} (x(0) - x0) + ∑_j D{k,j} (u(j) - u_ref(j)) + ∑_j E{k,j} L_j` with `x(0)` the first window, the stacked inputs `feed p u`, and `L_j = [L_x; L_y]` the `linResidual` of the converted system's field and of the output equation at `(x_ref(j), u_ref(j))`. It is the residual itself, so nothing is claimed about its size (`L_y` is `0`, the output being linear). Real layer (`noncomputable`: real Jacobians by `fderiv`). Details below. |
| `display` | out-of-scope | n/a — plotting/display |  |
| `getPrintSystemInfo` | out-of-scope | n/a — plotting/display |  |
| `identify` | out-of-scope | n/a — solver-dependent | result determined by genetic programming (`rungp`) |
| `nonlinearARX` | float | [`NonlinearARX`](../../../src/CORALean/ContDynamics/NonlinearARX/NonlinearARX.lean), [`NonlinearARX.toNonlinearSysDT_isTrajectory`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/ToNonlinearSysDTIsTrajectory.lean) · float: [`NonlinearARX.FloatModel`](../../../src/CORALean/ContDynamics/NonlinearARX/Definitions/FloatModel.lean), [`NonlinearARX.FloatModel.Encloses.toNonlinearSysDTFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/FloatModelEnclosesToNonlinearSysDTFloat.lean) | route a — float: a `NonlinearARX.FloatModel` is an interval extension of `f_ARX` tied to it by `Encloses`; its conversion `toNonlinearSysDTFloat` is the float model of the converted system (`Encloses.toNonlinearSysDTFloat`), which `NonlinearSysDT.simulateBoxFloat` and `NonlinearARX.simulateBoxFloat` run. Real side: the structure (`f` over `ℝ`, order `p`, dimensions) with its ARX-form `IsTrajectory`, and the theorem that every ARX run is a run of its `NonlinearSysDT` conversion; the cached Jacobian, Hessian and tensor are the converted system's `LinStep` |
| `nonlinearSysDT` | float | [`NonlinearARX.toNonlinearSysDT`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/ToNonlinearSysDT.lean), [`NonlinearARX.toNonlinearSysDT_step`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/ToNonlinearSysDTStep.lean) · float: [`NonlinearARX.FloatModel.toNonlinearSysDTFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/ToNonlinearSysDTFloat.lean), [`NonlinearARX.FloatModel.Encloses.toNonlinearSysDTFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/FloatModelEnclosesToNonlinearSysDTFloat.lean), [`NonlinearARX.eval_windowTrees`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/EvalWindowTrees.lean) | route a — float: `toNonlinearSysDTFloat` moves the boxes of the window up a block and reads the extension of `f_ARX` newest first, as the real conversion; `Encloses.toNonlinearSysDTFloat` says it encloses the converted system. Real side: state of `dim_y · p` stacking the last outputs, input of `dim_u (p+1)` stacking the inputs, as CORA; `f_ARX` reads its arguments newest first, so the blocks are reversed on the way in |
| `reach` | float | [`NonlinearARX.reach_outer`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/ReachOuter.lean), [`NonlinearARX.output_outer`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/OutputOuter.lean), [`NonlinearSysDT.reach`](../../../src/CORALean/ContDynamics/NonlinearSysDT/Operations/Reach.lean), [`NonlinearARX.outputSel`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/OutputSel.lean) | route b — generic over the scalar `𝕋` and the set representation, computable (outer): through `NonlinearSysDT.reach_outer` on the conversion, the input set and the linearizations supplied; ARX-form reach itself is not stated, and no input dependency is lost, unlike `LinearARX`. cora-issue — CORA's `@nonlinearARX/reach.m` stores the empty set when `linReach` throws, and `check` accepts it, so any error silently makes the specification hold for that step ([`NonlinearARX.reachStepCora_holds_of_error`](../../../src/CORALean/ContDynamics/NonlinearARX/Counterexamples/ReachStepCora.lean)). Details below. |
| `simulate` | float | [`NonlinearARX.simulate`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/Simulate.lean), [`NonlinearARX.simulate_isTrajectory`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/SimulateIsTrajectory.lean), [`NonlinearARX.simulate_mem_reach`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/SimulateMemReach.lean) · float: [`NonlinearARX.simulateBoxFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Operations/SimulateBoxFloat.lean), [`NonlinearARX.simulate_mem_simulateBoxFloat`](../../../src/CORALean/ContDynamics/NonlinearARX/Theorems/SimulateMemSimulateBoxFloat.lean) | route a — outer: the stacked window of the real run lies in the boxes `simulateBoxFloat` computes, through the converted system and an interval extension of its field tied to it by `Encloses`; the simulated outputs are a `IsTrajectory`, and each window lies in the reach set |

## Details

**`computeGO` — float layer.** route a — outer: float `computeGOFloat` is
`NonlinearSysDT.computeGOFloat` of the converted float model, whose Jacobians are CORA's
`A_tilde = [A_tilde_firstRows; A_lin]`, `B_tilde = [B_tilde_firstRows; B_lin]` from a
`FloatJacModel` of `f_ARX` (enclosing it, its Jacobian blocks at every point of a box, and
differentiable there), with `outputSel` as the output equation. The reference run as boxes and every
parameter as an interval matrix, rounded outward, holding the real ones from the real value of the
float `x0`, `u_ref`, an enclosure and not the identity below. The residuals `L_j` are not bounded.

**`computeGO` — the relation to the nonlinear discrete-time system.** It is
`NonlinearSysDT.computeGO` of `toNonlinearSysDT` with the selection matrix `outputSel` as the output
equation (CORA's `C_tilde`, `A_tilde_firstRows` and `F_tilde` are the shift and the last block of
the converted field), whose Jacobian products are CORA's recursion `A_k{j+1} = A_k{j} A_tilde{k-j}`.
The reference run is the stacked-input run of the converted system, `y_ref(k) = f(y_last, u(k))`.
Step `k` is the window `stack y k`, CORA's step `k + p`, and the first `p` outputs are the window
`x0` itself, CORA's `C{k}`, `D{k,·}` for `k ≤ n_p`, which are not separate cells here. `x0` is a
point (CORA takes the center of a set). `compute_params = false` is not a separate row.

**`reach` — cora-issue account.** CORA's `@nonlinearARX/reach.m`, linearize branch: l. 137-155 wrap
`linReach` and the output-set computation in `try … catch`, and `catch` sets `Y_d = zonotope([])`
(the empty set). L. 158 stores it as `timePoint.set{k}` and l. 164-166 call `check`, which accepts
it (`contains` of an empty set is `true`, `@contSet/contains.m` l. 105; an unsafe set is disjoint
from it), so any error silently makes the specification hold for that step. The failing computation
is abstracted as an arbitrary error (read from the source, not run). Formalized as `reachStepCora`.


**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).