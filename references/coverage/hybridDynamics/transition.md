# hybridDynamics/@transition

CORA methods of `hybridDynamics/@transition/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `Transition`, `ParallelHybridAutomaton`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `convGuard` | float | [`Transition.convGuard`](../../../src/CORALean/HybridDynamics/Operations/TransitionConvGuard.lean), [`Transition.convGuard_guard_exact`](../../../src/CORALean/HybridDynamics/Theorems/TransitionConvGuardExact.lean), [`Transition.convGuard_guard_outer`](../../../src/CORALean/HybridDynamics/Theorems/TransitionConvGuardOuter.lean) | route b — the `'polytope'` branch, generic over the float scalar: the guard becomes the stacked-rows intersection with the invariant, exact (`=`) when both error boxes are certified to be the origin (`isErrFree`), as for every polytope a constructor builds. With an error box, `HPolytope.intersection` folds each box into its rows' slacks (`HPolytope.boxToSlack`), keeps every equality as one and contains the intersection (`⊆`). The `'conZonotope'` branch and the conversion of a non-polytope guard are not modelled |
| `derivatives` | out-of-scope | n/a — matlab-runtime |  |
| `display` | out-of-scope | n/a — plotting/display |  |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `eventFcn` | out-of-scope | n/a — matlab-runtime | ODE event callback |
| `guard2polytope` | float | [`Transition.guard2polytope`](../../../src/CORALean/HybridDynamics/Operations/TransitionGuard2Polytope.lean), [`Transition.guard2polytope_outer`](../../../src/CORALean/HybridDynamics/Theorems/TransitionGuard2PolytopeOuter.lean), [`Transition.guard2polytope_exact`](../../../src/CORALean/HybridDynamics/Theorems/TransitionGuard2PolytopeExact.lean), [`Transition.guard2polytope_interval`](../../../src/CORALean/HybridDynamics/Theorems/TransitionGuard2PolytopeInterval.lean) | route b — generic over the guard representations `G`, `P` and the scalar `𝕋`, computable: it only replaces the guard by `conv` of it, reset and target untouched. The guard's class is a type parameter, so CORA's dispatch (levelSet and polytope kept) is the choice of `conv`; outer (`⊆`) for an outer conversion, exact (`=`) only for an exact one, shown at ℝ for a box guard (`Interval.hPolytope_exact`); no exactness is claimed for a rounding `conv` |
| `isemptyobject` | out-of-scope | n/a — matlab-runtime |  |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `lift` | float | [`ParallelHybridAutomaton.liftTransition`](../../../src/CORALean/HybridDynamics/Parallel/Operations/LiftTransition.lean), [`ParallelHybridAutomaton.liftTransition_reset`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/LiftTransitionReset.lean), [`ParallelHybridAutomaton.liftSyncTransition`](../../../src/CORALean/HybridDynamics/Parallel/Operations/LiftSyncTransition.lean), [`ParallelHybridAutomaton.liftSyncTransition_reset`](../../../src/CORALean/HybridDynamics/Parallel/Theorems/LiftSyncTransitionReset.lean) | route b — generic over `Scalar 𝕋` with `ExactScalar 𝕋` (float instance), computable; `mergeFlows` is run at `Dyadic` in `Examples/RunnableFloat.lean`; `liftSyncTransition` lifts and synchronizes the same-label transitions of several components in one step, at the generic scalar and through a caller's `SyncLifting` (`Transition.synchronize` is the step for transitions already lifted, at `HPolytope ℝ`) |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `synchronize` | float | [`Transition.synchronize`](../../../src/CORALean/HybridDynamics/Operations/TransitionSynchronize.lean), [`Transition.synchronizeGuard_exact`](../../../src/CORALean/HybridDynamics/Theorems/TransitionSynchronizeGuardExact.lean), [`Transition.synchronizeGuard_outer`](../../../src/CORALean/HybridDynamics/Theorems/TransitionSynchronizeGuardOuter.lean), [`Transition.synchronize_reset`](../../../src/CORALean/HybridDynamics/Theorems/TransitionSynchronizeReset.lean), [`Transition.synchronizeTarget_apply`](../../../src/CORALean/HybridDynamics/Theorems/TransitionSynchronizeTargetApply.lean), [`Transition.synchronizeTargetCORA_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/TransitionSynchronizeTargetCORA.lean) · float: [`Transition.synchronizeFloat`](../../../src/CORALean/HybridDynamics/Operations/TransitionSynchronizeFloat.lean), [`Transition.synchronizeFloat_encloses`](../../../src/CORALean/HybridDynamics/Theorems/TransitionSynchronizeFloatEncloses.lean) | exact: the guard is the intersection of the guards (`=`, stacked rows at polytope guards whose error boxes are certified to be the origin, as a constructor builds them; outer, `⊆`, for guards with an error box), the reset at a point the sum of the component resets plus the pre-jump value at `idStates`. `resolve` (input binds of the reset's `B`) is not modelled, `Transition` has no `B`; mixed linear and nonlinear resets are not converted; cora-issue — CORA's `@transition/synchronize.m` indexes the target tuple by the whole vector `compIdx`, so the last synchronized transition's target wins for every participating component ([`ParallelHybridAutomaton.mergeTransitionSetsCora_wrong_target_counterexample`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/MergeTransitionSetsCoraTarget.lean), [`ParallelHybridAutomaton.mergeTransitionSetsCoraTarget`](../../../src/CORALean/HybridDynamics/Parallel/Counterexamples/MergeTransitionSetsCoraTarget.lean)). Details below. |
| `transition` | float | [`Transition.reset`](../../../src/CORALean/HybridDynamics/Operations/Basic.lean), [`Transition.reset_image_subset`](../../../src/CORALean/HybridDynamics/Theorems/ResetImageSubset.lean) · float: [`Transition.jumpFloat`](../../../src/CORALean/HybridDynamics/Operations/JumpFloat.lean), [`Transition.jumpFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/JumpFloatOuter.lean) | the float reset image is `W Rg ⊕ {w}` at a float zonotope, `w` stored floats so no `Real.OfInterval` is needed |

## Details

**`synchronize` — float layer.** route a, the guard contains the intersection of the guards and the
target is the real step, exact at any scalar. The reset sum is not exact at a float, so the reset is
`LinearReset.synchronizeFloat`'s bounds stored as a `Transition` at the scalar `Interval 𝕋`
(interval `W`, `w`), and contains the real reset sum, which at every point is the sum of the
component resets plus the pre-jump value at `idStates`.

**`synchronize` — cora-issue account.** CORA's `@transition/synchronize.m` builds the target tuple
by `target = locID; for i=1:length(compIdx) target(compIdx) = transList(i).target; end`. The index
is the whole vector `compIdx`, not `compIdx(i)`, so every iteration writes the target of transition
`i` to *all* participating components and the last transition's target wins. `mergeTransitionSets`
calls it with several transitions for a synchronization label (`labelCompIdx`), so two synchronized
transitions with targets `5` and `7` from locations `(1, 1)` land in `(7, 7)` instead of `(5, 7)`
(read from the source, not run). `Transition.synchronizeTarget` moves component `compIdx i` to the
target of transition `i`. `synchronizeTargetCORA` transcribes CORA's loop and the counterexample is
stated at `(1, 1)`, `compIdx = (0, 1)`, targets `(5, 7)`.

**`synchronize` — cora-issue account, continued.** The wrong target reaches the composed system: for
two components sharing one label with targets `2` and `3`, the merged transition built at
`mergeTransitionSets.m:140` targets `(3, 3)`, where a synchronized jump (`IsSyncRun.sync`,
`liftSyncTransition`) reaches `(2, 3)`, so `parallelHybridAutomaton/reach` continues from a wrong
location (the single-component branch at line ~98 is not affected; `mergeTransitionSetsCoraTarget`
models the labelled branch's target).


**`synchronize` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`isequal` — CORA.cpp's comparison.** The row stays out of scope as MATLAB code. For affine resets and halfspace guards,
`true` of CORA.cpp's comparison is proved to mean the same object up to the tolerance, every number within it and each region
in the other one with its rows enlarged by it, and the same object without a tolerance:
[`StoredTransition.isequalFloat_within`](../../../src/CORALean/HybridDynamics/Theorems/StoredTransitionIsequalFloatWithin.lean) and
[`StoredTransition.isequalFloat_exact`](../../../src/CORALean/HybridDynamics/Theorems/StoredTransitionIsequalFloatExact.lean).
