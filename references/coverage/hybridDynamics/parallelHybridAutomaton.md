# hybridDynamics/@parallelHybridAutomaton

CORA methods of `hybridDynamics/@parallelHybridAutomaton/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `ParallelHybridAutomaton`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `display` | out-of-scope | n/a — plotting/display |  |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `isemptyobject` | out-of-scope | n/a — matlab-runtime |  |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `locationProduct` | float | [`ParallelHybridAutomaton.locationProduct`](../../../src/CORALean/HybridDynamics/Parallel/Operations/LocationProduct.lean), [`ParallelHybridAutomaton.product`](../../../src/CORALean/HybridDynamics/Parallel/Operations/Product.lean), [`ParallelHybridAutomaton.IsRun.toProduct`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsRunToProduct.lean), [`ParallelHybridAutomaton.productWith`](../../../src/CORALean/HybridDynamics/Parallel/Operations/ProductWith.lean), [`ParallelHybridAutomaton.IsFlowLaw`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/IsFlowLaw.lean), [`ParallelHybridAutomaton.IsRun.toProductWith`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsRunToProductWith.lean), [`ParallelHybridAutomaton.IsRun.ofProduct`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsRunOfProduct.lean), [`ParallelHybridAutomaton.reachSetExact_product_eq`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ReachSetExactProductEq.lean), [`ParallelHybridAutomaton.Lifting.IsExact`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/LiftingExact.lean), [`ParallelHybridAutomaton.GlobalsDistinct`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/GlobalsDistinct.lean), [`ParallelHybridAutomaton.IsFlowLawConverse`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/IsFlowLawConverse.lean), [`ParallelHybridAutomaton.mergeInputSets`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeInputSets.lean), [`ParallelHybridAutomaton.mergeDistSets`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeDistSets.lean), [`ParallelHybridAutomaton.selectGlobal`](../../../src/CORALean/HybridDynamics/Parallel/Operations/SelectGlobal.lean) | route b — `productWith` is generic over `Scalar 𝕋` with `ExactScalar 𝕋`, computable, and is the float product `ParallelHybridAutomaton.reachFloat` runs (at `mergeFlows`); exact: `reachSetExact_product_eq` is an equality of exact reachable sets, `(P.product lift).reachSetExact R₀' ℓ₀ ℓ = stack '' P.reachSetExact R₀ ℓ₀ ℓ`, when the stacks of `R₀'` are the tuples of `R₀`. Semantics of a parallel stay: every component by its whole equation, its inputs bound to global inputs or to the feeding components' noise-free outputs `C x + D u + k`, the global inputs fed to a component a point of its `U` (CORA constrains only global inputs). All run theorems are proved once for any flow with `IsFlowLaw` / `IsFlowLawConverse` (`productWith`). Details below. |
| `mergeFlows` | float | [`ParallelHybridAutomaton.mergeFlowsLinearSys`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeFlowsLinearSys.lean), [`ParallelHybridAutomaton.mergeFlowsLinearSys_flow`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/MergeFlowsLinearSysFlow.lean), [`ParallelHybridAutomaton.mergeFlowsLinearSys_isFlowLaw`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/MergeFlowsLinearSysFlowLaw.lean), [`ParallelHybridAutomaton.mergeFlowsLinearSys_isFlowLawConverse`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/MergeFlowsLinearSysFlowLawConverse.lean), [`ParallelHybridAutomaton.IsFeedthroughFree`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/IsFeedthroughFree.lean) · float: [`ParallelHybridAutomaton.mergeFlows`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeFlows.lean), [`ParallelHybridAutomaton.mergeFlows_isFlowLaw`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/MergeFlowsFlowLaw.lean), [`ParallelHybridAutomaton.HasStateBound`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/HasStateBound.lean), [`ParallelHybridAutomaton.IsSelfBindFree`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/IsSelfBindFree.lean), [`ParallelHybridAutomaton.mergeFlows_selfBind_counterexample`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/MergeFlowsSelfBind.lean) | route b — `mergeFlowsLinearSys` is CORA's `aux_mergeFlowsLinearSys` over a commutative ring (exact sums; no float scalar is one), its theorem at `ℝ`: `Amerged` with `B(:,j) C_c(s,:)` for each input bound to an output, `Bmerged` with `B(:,j)` and `B(:,j) D_c(s,:)` through the global inputs, `cMerged` with `B(:,j) k_c(s)`, `Emerged` block diagonal, `Fmerged` with `B(:,j) F_c(s,:)`, output `C = I` (bindings are `ResolveSource`, CORA's `bindsInputs`). The nonlinear branch (symbolic) is not modelled. cora-issue — CORA's `aux_mergeFlowsNonlinearSys` never writes the output of a feeding component into `u_(j)`, so the receiving component sees the input `0`; the dependency test is there the equation `y x' v = y x' 0` for all `x'`, `v` (read from the source, not run) ([`ParallelHybridAutomaton.feedInputCora`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/MergeFlowsNonlinearCora.lean), [`ParallelHybridAutomaton.feedInputCora_counterexample`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/MergeFlowsNonlinearCora.lean)). Details below. |
| `mergeInvariants` | float | [`ParallelHybridAutomaton.mergeInvariants`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeInvariants.lean), [`ParallelHybridAutomaton.Lifting`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/Lifting.lean), [`ParallelHybridAutomaton.invariantCutCora`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/InvariantCutCora.lean), [`ParallelHybridAutomaton.invariantCutDocumented`](../../../src/CORALean/HybridDynamics/Parallel/Operations/InvariantCutDocumented.lean), [`ParallelHybridAutomaton.invariantCutCora_counterexample`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/InvariantCutCora.lean) | route b — generic over `Scalar 𝕋`, computable (`lift.inv` of the components' invariants); the guarantee `Lifting.mem_inv` is stated for the generic `𝕋`. No complement cut is made, so the product's invariant is the larger uncut one, which keeps `IsRun.toProduct`; the cut itself is not formalized (complements are not in `ContSet`). CORA's `@parallelHybridAutomaton/mergeInvariants.m` cuts a component's invariant by the complement of every polytope guard, whether or not its label is merged, because its condition `polytope \|\| levelSet && label merged` parses differently from its comment. Details below. |
| `mergeTransitionSets` | float | [`ParallelHybridAutomaton.mergeTransitionSets`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeTransitionSets.lean), [`ParallelHybridAutomaton.liftTransition`](../../../src/CORALean/HybridDynamics/Parallel/Operations/LiftTransition.lean), [`ParallelHybridAutomaton.liftTransition_reset`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/LiftTransitionReset.lean), [`ParallelHybridAutomaton.IsRun.toProduct`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsRunToProduct.lean), [`ParallelHybridAutomaton.SyncLabels`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/SyncLabels.lean), [`ParallelHybridAutomaton.SyncLifting`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/SyncLifting.lean), [`ParallelHybridAutomaton.SyncLabels.pick`](../../../src/CORALean/HybridDynamics/Parallel/Operations/SyncPick.lean), [`ParallelHybridAutomaton.liftSyncTransition`](../../../src/CORALean/HybridDynamics/Parallel/Operations/LiftSyncTransition.lean), [`ParallelHybridAutomaton.liftSyncTransition_reset`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/LiftSyncTransitionReset.lean), [`ParallelHybridAutomaton.mergeTransitionSetsSync`](../../../src/CORALean/HybridDynamics/Parallel/Operations/MergeTransitionSetsSync.lean), [`ParallelHybridAutomaton.productSync`](../../../src/CORALean/HybridDynamics/Parallel/Operations/ProductSync.lean), [`ParallelHybridAutomaton.IsSyncRun`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/IsSyncRun.lean), [`ParallelHybridAutomaton.IsSyncRun.toProductSync`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsSyncRunToProduct.lean), [`ParallelHybridAutomaton.boxSyncLifting`](../../../src/CORALean/HybridDynamics/Parallel/Operations/BoxSyncLifting.lean) | route b — generic over `Scalar 𝕋` with `ExactScalar 𝕋` (float instance), computable; `mergeFlows` is run at `Dyadic` in `Examples/RunnableFloat.lean`; without labels (`mergeTransitionSets`) every transition is lifted alone. With labels (`mergeTransitionSetsSync`) an unlabeled transition is lifted alone and a labeled one only together with the same-label transition of every participant (`liftSyncTransition`: the conjunction of the guards, each participant's reset on its block, the identity elsewhere, every participant's target moved; per-component, not CORA's loop, [`transition` `synchronize`](transition.md)). Soundness direction only: `IsSyncRun.toProductSync` (a labeled parallel run, stacked, is a run of `productSync`); the converse for labels is not proved. Details below. |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `parallelHybridAutomaton` | float | [`ParallelHybridAutomaton.IsRun.mem_of_isInvariant`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/IsRunMemOfInvariant.lean), [`ParallelHybridAutomaton`](../../../src/CORALean/HybridDynamics/Parallel/ParallelHybridAutomaton.lean), [`ParallelHybridAutomaton.boxLifting`](../../../src/CORALean/HybridDynamics/Parallel/Operations/BoxLifting.lean), [`ParallelHybridAutomaton.zonoLifting`](../../../src/CORALean/HybridDynamics/Parallel/Operations/ZonoLifting.lean), [`ParallelHybridAutomaton.conZonoLifting`](../../../src/CORALean/HybridDynamics/Parallel/Operations/ConZonoLifting.lean), [`Zonotope.stackProd_exact`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ZonotopeStackProdExact.lean), [`ConZonotope.stackProd_exact`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ConZonotopeStackProdExact.lean), [`ParallelHybridAutomaton.stateBinds`](../../../src/CORALean/HybridDynamics/Parallel/Operations/StateBinds.lean), [`ParallelHybridAutomaton.stateBinds_partition`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/StateBindsPartition.lean) | route b — generic over `Scalar 𝕋`, computable; `mergeFlows` is run at `Dyadic` in `Examples/RunnableFloat.lean`; components' locations flow by their whole `linearSys` equation, `bindsInputs` binds an input to a global input or to another component's output (`ResolveSource`), every location of a component having the same numbers of inputs and outputs, as CORA's. The constructor's lifting of sets is the caller's `Lifting`, with three real instances: `boxLifting` (boxes), `zonoLifting` (zonotopes: `Zonotope.stackProd` of the disturbance sets, and of the input sets read through `selectGlobal`) and `conZonoLifting` (constrained zonotopes), each exact where no global input feeds two inputs (`boxLifting` also needing nonempty boxes). Details below. |
| `reach` | float | [`ParallelHybridAutomaton.reachSetExact`](../../../src/CORALean/HybridDynamics/Parallel/Definitions/ReachSetExact.lean), [`ParallelHybridAutomaton.reachSetExact_subset_isInvariant`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ReachSetExactSubsetInvariant.lean) · float: [`ParallelHybridAutomaton.reachFloat`](../../../src/CORALean/HybridDynamics/Parallel/Operations/ReachFloat.lean), [`ParallelHybridAutomaton.reachFloat_outer`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ReachFloatOuter.lean), [`ParallelHybridAutomaton.reachSetExact_productWith_eq`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/ReachSetExactProductWithEq.lean) | route a — the product at the exactly assembled flow (`productWith` at `mergeFlows`, `mergeInputSets`, `mergeDistSets`; sound at state-bound components without self-binding) run by `HybridAutomaton.reachFloat` from the float zonotope of the stacked initial states. Every run of the parallel automaton whose product run fits the horizon `tFinal` and the jump bound `K` ends in a computed set of its final location tuple (an outer enclosure; the exact sets are equal, not only included, under the flow laws and an exact `Lifting`: `reachSetExact_productWith_eq`). cora-issue — CORA's `@parallelHybridAutomaton/reach.m` indexes the whole `Rtemp` instead of `Rtemp(i)`, so a merged nonlinear flow whose initial set is split stops with a MATLAB error; Not formalized; no Lean link (a MATLAB error). Details below. |
| `simulate` | — | — | R-CTSIM: simulates each location by the continuous `simulate`, which calls `ode45` or `ode15s` |
| `simulateRandom` | out-of-scope | n/a — random/sampling | cora-issue — CORA's `@parallelHybridAutomaton/simulateRandom.m` (l. 52) draws `time = linspace(tStart, tFinal, nrConstInp)` and loops `for g = 1:length(time)-1`; `@hybridAutomaton/simulateRandom.m` (l. 61) uses `nrConstInp+1`. The parallel automaton thus simulates `nrConstInp - 1` constant-input segments (default 10, so 9), and with `nrConstInp = 1` none: `linspace(a, b, 1)` is `b`, the loop does not run and every returned trajectory is empty (read from the source, not run). Formalized as MATLAB's `linspace` and the two time grids, with the segment counts; [`ParallelHybridAutomaton.simulateRandomTimesCora_segments`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/SimulateRandomTimesCora.lean), over [`ParallelHybridAutomaton.simulateRandomTimesCora`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/SimulateRandomTimesCora.lean) and [`HybridAutomaton.simulateRandomTimes`](../../../src/CORALean/HybridDynamics/Operations/SimulateRandomTimes.lean); read from the source, not run |

## Details

**`locationProduct` — the product location.** The product location at `ℝ` has its flow
`mergeFlowsLinearSys` (CORA's `aux_mergeFlowsLinearSys`, exact sums, so at `ℝ` only, the float
product being `productWith` at `mergeFlows`). Its input set is `mergeInputSets` (CORA's
`aux_mergeInputSet` in `reach`: global-input vectors, through the caller's `Lifting.input`, which
`selectGlobal` implements for boxes and zonotopes by reading each global input off the first input
bound to it). Its disturbance set is `mergeDistSets` (CORA's `aux_mergeDistNoiseSet`, the product of
the components' `W`).

**`locationProduct` — both directions.** Both directions hold. `IsRun.toProduct` says a parallel
run, stacked, is a run of the product (under `IsFeedthroughFree`, CORA's own check against algebraic
loops). `IsRun.ofProduct` says a product run is a parallel run on the blocks of its states. Both are
under `Lifting.IsExact`, `GlobalsDistinct` (no global input feeds two inputs: a lifted box or
zonotope reads a global input off one of its feeders) and nonempty component input sets.

**`mergeFlows` — the theorem.** `mergeFlowsLinearSys_flow`: at every stacked coordinate the merged
right-hand side `A x + B g + c + E w` is the component's own `Aᵢ xᵢ + Bᵢ uᵢ + cᵢ + Eᵢ wᵢ` for inputs
that obey the bindings with noise-free bound outputs, under `IsFeedthroughFree` (CORA's own check
that a feeding output has no feedthrough from output-bound inputs). It is the product's flow
(`mergeFlowsLinearSys_isFlowLaw`, and the converse).

**`mergeFlows` — differences in `Fmerged`.** Differences in `Fmerged` only: CORA assigns each
`B(:,j) F_c(s,:)` (a second input bound to the same component overwrites the first, this adds),
numbers the noise blocks by the components' disturbance counts (this stacks their noises), and keeps
the bound outputs' noise in the merged output equation, where it acts on the state.

**`mergeFlows` — float layer.** `mergeFlows` assembles the same matrices without arithmetic
(computable, generic over `Scalar 𝕋` with `ExactScalar 𝕋`, run at `Dyadic` in
`Examples/RunnableFloat.lean`) at state-bound components (`HasStateBound`: `B`, `C` identities, `D`,
`k` zero, CORA's `C = 1` case). It is exact under `IsSelfBindFree`: no input is bound to its own
component's output at a nonzero `A` entry, where CORA's `A + B C` adds and `mergeFlows` replaces.
The counterexample `mergeFlows_selfBind_counterexample` is `ẋ = x + u`, `u = y = x`, where
`mergeFlows` has `1` and CORA's merge `2`.

**`mergeFlows` — cora-issue account.** CORA's `@parallelHybridAutomaton/mergeFlows.m`,
`aux_mergeFlowsNonlinearSys`, resolves an input `j` bound to the output of another component (l.
261-306): `u_` starts as `sym(zeros(..))` (l. 259), and `u_(j) = outTemp` is assigned only if the
output does not depend on the feeding component's inputs (l. 280-282). In the other branch (l.
284-304) every occurring `uTemp(uu)` is replaced in `outTemp` by the global input it is bound to,
and the loop ends: `outTemp` is never written to `u_(j)`. The receiving component's flow
`flow.mFile(x(stateBinds),u_)` (l. 309) then sees the input `0`. For the feeding output
`y = x_A + u_A` (`u_A` the global input, a `linearSys` with `C = 1`, `D = 1` converted by
`nonlinearSys`, l. 43-47) and `ẋ_B = u_B` with `u_B` bound to `y`, the merged flow should have
`ẋ_B = x_A + u(1)`, and CORA's has `ẋ_B = 0`. One nonlinear component is enough to take this path
(l. 38-48). The linear merge carries the same case through `D` (`Bmerged += B(:,j)*d`, l. 202-205).
The merged system is not the automaton's, so `reach` computes the sets of a system without that
input (read from the source, not run).

**`mergeFlows` — cora-issue account, continued.** Formalized for one state coordinate and one input
as printed (`ParallelHybridAutomaton.feedInputCora`, the symbolic dependency test a parameter), with
a counterexample theorem.

**`mergeFlows` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`mergeTransitionSets` — what the caller supplies.** The labels and their participants are data the
caller supplies (`SyncLabels`), as CORA computes them in `priv_labelOccurrences`. The guard
conjunction is `SyncLifting.guardAll`, supplied as `Lifting` is (`boxSyncLifting`). One transition
per label per location is taken (`find?`; CORA's constructor enforces it).

**`mergeTransitionSets` — not modelled.** Not modelled: CORA's `resolve` of output-bound inputs in
the reset, and mixed linear/nonlinear resets.

**`parallelHybridAutomaton` — invariants and guards.** Invariants and guards are `HPolytope` in all
three, since a guard lifted to the product is a cylinder and no zonotope is unbounded. Real layer
only, no float `Lifting` instance.

**`reach` — the lifting.** The `Lifting` that stacks the invariants, guards, inputs and disturbances
is supplied by the caller. No float instance of it is written.

**`reach` — cora-issue account.** CORA's `@parallelHybridAutomaton/reach.m` (l. 187-189) stores each
of the `size(Rtemp,1)` reachable sets of a location with
`reachSet(Rtemp.timePoint, Rtemp.timeInterval, parent, locID)`, indexing the whole `Rtemp` instead
of `Rtemp(i)` as `@hybridAutomaton/reach.m` (l. 155-156) does. For two or more rows the
comma-separated list expands to six or more arguments and the constructor's
`assertNarginConstructor(1:4,nargin)` errors. More than one row arises when the merged flow is a
`nonlinearSys` (`mergeFlows.m` l. 54-60, one nonlinear component suffices) and `initReach` splits
the initial set (l. 61-73). The omitted `aux_outputSet` is harmless: the merged flow has the
identity output. A MATLAB error, not a wrong value (read from the source, not run).

**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`mergeInvariants` — the guarantee.** Guarantee is the structure field `Lifting.mem_inv` (a point
whose blocks lie in the component invariants lies in the lifted one), not a separate theorem.

**`mergeInvariants` — the cut.** CORA's `@parallelHybridAutomaton/mergeInvariants.m`
intersects a component's invariant with the complement of a transition's guard
`if isa(guard,'polytope') || isa(guard,'levelSet') && ismember(syncLabel,mergedLabels)`, commented
"if the corresponding transition's synchronization label is active in the composed location". `&&`
binds tighter than `||`, so the test is `polytope || (levelSet && label merged)`. Every polytope
guard is cut, whether or not its label is merged, an unlabeled transition's included (read from the
source, not run). The product's invariant then excludes the guard region of every polytope-guarded
transition, which forces the jump there (the product is urgent) and loses the runs that stay in the
guard region. With the documented test only the merged labels' guards are cut. Formalized as CORA
computes the condition (`invariantCutCora`) beside the documented one (`invariantCutDocumented`)
with a counterexample theorem at an unlabeled polytope guard. `mergeInvariants` makes no cut, so the
product's invariant is the uncut one and `IsRun.toProduct` holds for it.

**`simulateRandom` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`isequal` — CORA.cpp's comparison.** The row stays out of scope as MATLAB code. For components with linear flows and halfspace regions,
`true` of CORA.cpp's comparison is proved to mean the same object up to the tolerance, every number within it and each region
in the other one with its rows enlarged by it, and the same object without a tolerance:
[`StoredLocation.isequalParallelFloat_within`](../../../src/CORALean/HybridDynamics/Theorems/StoredParallelIsequalFloatWithin.lean) and
[`StoredLocation.isequalParallelFloat_exact`](../../../src/CORALean/HybridDynamics/Theorems/StoredParallelIsequalFloatExact.lean).
