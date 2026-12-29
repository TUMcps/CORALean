# hybridDynamics/@hybridAutomaton

CORA methods of `hybridDynamics/@hybridAutomaton/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `HybridAutomaton`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `bestInitialMode` | — | — | R-CTSIM: ranks the modes by the continuous `simulate`, which calls `ode45` or `ode15s`, and `interp1` |
| `derivatives` | out-of-scope | n/a — matlab-runtime |  |
| `display` | out-of-scope | n/a — plotting/display |  |
| `dynamicsEncodingMILP` | out-of-scope | n/a — solver-dependent | cora-issue — CORA's `@hybridAutomaton/dynamicsEncodingMILP.m` leaves the `B` of a reset out (l. 182-183), so runs with a reset input are infeasible. A location change is not tied to a transition (l. 216-222), and of a guard only `Ae x = be` is read (l. 210), so runs that do not exist are feasible. A location without transitions, built with `transition()`, fails (l. 421). No Lean witness, a mixed-integer encoding for an external solver is not modelled (run in MATLAB, see Details) |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `falsify` | out-of-scope | n/a — solver-dependent | optimisation and wall-clock search for a falsifying trajectory |
| `hybridAutomaton` | float | [`HybridAutomaton.IsRunOn.mem_of_isInvariantOn`](../../../src/CORALean/HybridDynamics/Theorems/IsRunOnOuter.lean), [`HybridAutomaton.IsRun.mem_of_isInvariant`](../../../src/CORALean/HybridDynamics/Theorems/IsRunOuter.lean), [`HybridAutomaton.isInvariant_of_enclosure`](../../../src/CORALean/HybridDynamics/Theorems/InvariantOfEnclosure.lean), [`HybridAutomaton.isInvariant_of_enclosure_cut`](../../../src/CORALean/HybridDynamics/Theorems/InvariantOfEnclosureCut.lean), [`HybridAutomaton`](../../../src/CORALean/HybridDynamics/HybridAutomaton.lean) | route b — the automaton, its runs and its invariants are generic over `Scalar 𝕋` and the location representations; instantiated at float in `Examples/ReachFloat.lean` |
| `identify` | out-of-scope | n/a — solver-dependent | result determined by clustering and decision-tree learning |
| `isemptyobject` | out-of-scope | n/a — matlab-runtime |  |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `reach` | float | [`HybridAutomaton.reachSetExact`](../../../src/CORALean/HybridDynamics/Definitions/ReachSetExact.lean), [`HybridAutomaton.reachLocationsExact`](../../../src/CORALean/HybridDynamics/Definitions/ReachSetExact.lean), [`HybridAutomaton.IsRun.reachSetExact_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachSetExactOuter.lean), [`HybridAutomaton.reachSetExact_subset_isInvariant`](../../../src/CORALean/HybridDynamics/Theorems/ReachSetExactSubsetInvariant.lean), [`HybridAutomaton.IsRun.reachLocationsExact_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachLocationsExactOuter.lean) · float: [`HybridAutomaton.reachFloat`](../../../src/CORALean/HybridDynamics/Operations/ReachFloat.lean), [`HybridAutomaton.reachFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachFloatOuter.lean), [`HybridAutomaton.reachSetExact_subset_reachFloat`](../../../src/CORALean/HybridDynamics/Theorems/ReachSetExactSubsetReachFloat.lean), [`HybridAutomaton.IsRunUntil`](../../../src/CORALean/HybridDynamics/Definitions/IsRunUntil.lean), [`HybridAutomaton.isRun_iff_exists_isRunUntil`](../../../src/CORALean/HybridDynamics/Theorems/IsRunIffExistsIsRunUntil.lean), [`HybridAutomaton.reachSetExact_eq_iUnion_isRunUntil`](../../../src/CORALean/HybridDynamics/Theorems/ReachSetExactEqIUnionIsRunUntil.lean), [`HybridAutomaton.reachSoundFloat`](../../../src/CORALean/HybridDynamics/Operations/ReachSoundFloat.lean), [`HybridAutomaton.reachSoundFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachSoundFloatOuter.lean), [`ExprAutomaton.reachSoundFloat`](../../../src/CORALean/HybridDynamics/Operations/ExprReachSoundFloat.lean), [`ExprAutomaton.reachSoundFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ExprReachSoundFloatOuter.lean), [`RegionAutomaton.reachFloat`](../../../src/CORALean/HybridDynamics/Operations/RegionReachFloat.lean), [`RegionAutomaton.reachFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/RegionReachFloatOuter.lean) | float side: zonotope states, halfspace guards and invariants; encloses every run lasting at most `tFinal` with at most `K` jumps (`IsRunUntil`, which is a `IsRun` with a duration bound). Each stay is taken over the whole `tFinal` rather than the time left, and the guard is met by the box method; run on the bouncing ball at `Dyadic 24` in `Examples/BouncingBallFloat.lean`. cora-issue — CORA's `aux_set_HA_inputs` writes `uloc{i} = ...` where `uloc = ...` was meant, so a numeric `params.u` is not applied to the locations as given; [`HybridAutomaton.ulocCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/UlocCora.lean), over [`HybridAutomaton.ulocCora`](../../../src/CORALean/HybridDynamics/Counterexamples/UlocCora.lean) and [`HybridAutomaton.uloc`](../../../src/CORALean/HybridDynamics/Operations/Basic.lean). Details below. |
| `simulate` | — | — | R-CTSIM: simulates each location by the continuous `simulate`, which calls `ode45` or `ode15s` |
| `simulateRandom` | out-of-scope | n/a — random/sampling |  |
| `viewGraph` | out-of-scope | n/a — plotting/display |  |

## Details

**`reach` — the queue.** `HybridAutomaton.reachQueueFloat` is CORA's loop of `reach.m`, with its queue of
sets waiting for a location, its time bookkeeping and its branches
([`ReachQueueFloat`](../../../src/CORALean/HybridDynamics/Operations/ReachQueueFloat.lean),
[`ReachQueueLoopFloat`](../../../src/CORALean/HybridDynamics/Operations/ReachQueueLoopFloat.lean),
[`ReachQueueStepFloat`](../../../src/CORALean/HybridDynamics/Operations/ReachQueueStepFloat.lean)).

A pass takes `Reach.stepCount` steps of `Location.stayFloat` (stopped at the first set certified
disjoint from the invariant), lists the hits with `Location.potInt`, groups them with
`Location.guardGroups` and makes one entry per crossing with `Location.queueJumpFloat` (the box of
`zonoGirard` with the `'box'` basis, a hyperplane guard, the reset).

Outer:
[`HybridAutomaton.reachQueueFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachQueueFloatOuter.lean),
from the loop
([`reachQueueLoopFloat_encloses`](../../../src/CORALean/HybridDynamics/Theorems/ReachQueueLoopFloatEncloses.lean)),
the pass
([`reachQueueStepFloat_encloses`](../../../src/CORALean/HybridDynamics/Theorems/ReachQueueStepFloatEncloses.lean)),
the stay and its window
([`stayFloat_outer_window`](../../../src/CORALean/HybridDynamics/Theorems/LocationStayFloatOuter.lean),
[`takeThrough`](../../../src/CORALean/Global/TakeThrough.lean)),
the groups
([`guardGroups_mem`](../../../src/CORALean/HybridDynamics/Theorems/GuardGroupsMem.lean)).

The crossing
([`queueJumpFloat_encloses`](../../../src/CORALean/HybridDynamics/Theorems/LocationQueueJumpFloatEncloses.lean),
[`dotProduct_of_hyperplane`](../../../src/CORALean/ContSet/HPolytope/Float/Theorems/HyperplaneSound.lean),
[`mem_queueSetsFloat_of_jump`](../../../src/CORALean/HybridDynamics/Theorems/LocationMemQueueSetsFloatOfJump.lean),
[`guardOrientFloat?_sound`](../../../src/CORALean/HybridDynamics/Theorems/LocationGuardOrientFloatSound.lean),
[`inHalfspace_sound`](../../../src/CORALean/ContSet/HPolytope/Float/Theorems/InHalfspaceSound.lean))
and the step count
([`stepCount_real`](../../../src/CORALean/ContDynamics/Reach/Theorems/StepCountReal.lean)).

Every run that
starts at `tStart` in the initial set and ends one step before `tFinal` ends in a time-interval set of
a branch of its end location, for the orthogonal basis `eye(n)` and no transition into `finalLoc`
(a stay is cut at whole steps, as CORA's `tStart:timeStep:tFinal`).

**`reach` — `checkFlow` in the queue.** `options.checkFlow`, default true as CORA: before the intersection
`Location.queueSetsFloat` filters the sets of a crossing with `Location.checkFlowFloat`, the normal
turned out of the invariant by `Location.guardOrientFloat?`, and the crossing is dropped when no set
is kept; the jump times keep the group's first and last set before the filter, as CORA's `minInd`,
`maxInd`. With it on, the runs of the theorem are those with positive dwell time at every jump
(`IsRunUntilDwell`): a set whose flow points strictly into the invariant is dropped, and a run that
jumps at once from a state on the guard is where it would go (the crossing lemma, `location.md`).
With it off, every run, as before.

Not modelled: the swap of a lone
hyperplane hit for the next time-point set (sound only for a flow that crosses the hyperplane at
that instant). Also not modelled: the specifications, the `pca` and `flow` bases, the guard methods
other than `zonoGirard`, and guards that are not a bare hyperplane (the pass then fails).

**`reach` — the reach that holds every run (CORA.cpp#641).** `HybridAutomaton.reachSoundFloat` is the
loop of `reach.m` with the options of the benchmarks of CORA.cpp whose flows are linear: start sets that
are bundles, `guardIntersect` `'zonoGirard'`, `'nondetGuard'` and `'conZonotope'` in any list of bases, any
polytope as guard, and horizons that the step size does not divide.

What the theorem says. [`HybridAutomaton.reachSoundFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ReachSoundFloatOuter.lean): at every
sound dtype, every run of the automaton from the initial bundle that lasts at most `tFinal - tStart`,
under any inputs in `U` and disturbances in `W`, ends in a set of a branch of its last location, and the
times printed with the set hold the time of the state. No margin before `tFinal`, no bound on the number
of jumps, no hypothesis on the automaton. Two kinds of runs are left out: those that enter a final
location (`params.finalLoc`), whose states CORA does not compute either, and, with `checkFlow`, those
that jump at once from a state on the guard. A run of `HybridAutomaton.IsRunUntilDwell` is one of these
runs ([`HybridAutomaton.IsRunUntilDwell.isRunAt`](../../../src/CORALean/HybridDynamics/Theorems/IsRunUntilDwellIsRunAt.lean)).

The parts. The queue ([`soundQueueFloat`](../../../src/CORALean/HybridDynamics/Operations/SoundQueueFloat.lean),
[`HybridSystem.soundQueueFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/SoundQueueFloatOuter.lean)) and the visit of a location
([`hybridVisitFloat`](../../../src/CORALean/HybridDynamics/Operations/HybridVisitFloat.lean),
[`hybridVisitFloat_enclosesStays`](../../../src/CORALean/HybridDynamics/Theorems/HybridVisitFloatEnclosesStays.lean)) are proven for any hybrid
system ([`HybridSystem`](../../../src/CORALean/HybridDynamics/Definitions/HybridSystem.lean)), any kind of set and any flow with sound windows
([`IsFlowTube`](../../../src/CORALean/HybridDynamics/Definitions/FlowTube.lean)). For linear flows they are

* the stay: [`LinearSys.tubeFloat`](../../../src/CORALean/HybridDynamics/Operations/LinearTubeFloat.lean),
  [`LinearSys.tubeFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/LinearTubeFloatOuter.lean), the steps of the certified `verify`
  (`LinearSys.verifyZonoStepFloat`) with CORA's reduction, their rounding error carried in the Lyapunov
  weight of the location where one is given, the bend of the flow optionally bounded from its speed
  (`contDynamics/linearSys.md`), a last shorter step where one is needed
  ([`flowTubeFloat`](../../../src/CORALean/HybridDynamics/Operations/FlowTubeFloat.lean), [`flowTubeFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowTubeFloatOuter.lean));
* the crossing time: [`Location.pinCrossingFloat`](../../../src/CORALean/HybridDynamics/Operations/PinCrossingFloat.lean),
  [`Location.pinCrossingFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/PinCrossingFloatOuter.lean), in place of the swap of
  `potInt` (`location.md`);
* the cut: [`Location.guardCutFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardCutFloat.lean),
  [`Location.guardCutFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardCutFloatOuter.lean), per basis one member, for bundles;
* the jumps: [`Location.guardCrossingsFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardCrossingsFloat.lean),
  [`Location.guardCrossingsFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardCrossingsFloatOuter.lean);
* the visit: [`Location.soundVisitFloat`](../../../src/CORALean/HybridDynamics/Operations/LocationSoundVisitFloat.lean),
  [`Location.soundVisitFloat_enclosesStays`](../../../src/CORALean/HybridDynamics/Theorems/LocationSoundVisitFloatEnclosesStays.lean).

**`reach` — nonlinear flows.** [`ExprAutomaton.reachSoundFloat`](../../../src/CORALean/HybridDynamics/Operations/ExprReachSoundFloat.lean) runs the same
queue for an automaton whose flows are given by expressions
([`ExprAutomaton`](../../../src/CORALean/HybridDynamics/Definitions/ExprAutomaton.lean), its runs [`ExprAutomaton.system`](../../../src/CORALean/HybridDynamics/Operations/ExprAutomatonSystem.lean)): every step is
`linReach` with `alg` `'lin'` and the error loop, its sets reduced as `post` does
([`NonlinearSys.FloatHessModel.tubeFloat`](../../../src/CORALean/HybridDynamics/Operations/NonlinearTubeFloat.lean),
[`NonlinearSys.FloatHessModel.Encloses.tubeFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearTubeFloatOuter.lean)).
[`ExprAutomaton.reachSoundFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/ExprReachSoundFloatOuter.lean) says of it what
`HybridAutomaton.reachSoundFloat_outer` says of the linear one, jumps at once from a state on the guard
included. A stay ends at any time of a step, and a nonlinear flow need not go on from there, so the step is
proven for shorter runs too
([`NonlinearSys.oneStepFloat_outer_of_le`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/OneStepFloatOuterOfLe.lean),
[`NonlinearSys.FloatHessModel.Encloses.linReachLoopFloat_outer_of_le`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/LinReachLoopFloatOuterOfLe.lean)).
The visit is [`ExprLocation.soundVisitFloat`](../../../src/CORALean/HybridDynamics/Operations/ExprLocationSoundVisitFloat.lean),
[`ExprLocation.soundVisitFloat_enclosesStays`](../../../src/CORALean/HybridDynamics/Theorems/ExprLocationSoundVisitFloatEnclosesStays.lean).

**`reach` — polynomial zonotopes and level sets.** [`RegionAutomaton.reachFloat`](../../../src/CORALean/HybridDynamics/Operations/RegionReachFloat.lean) is the
same queue over polynomial zonotopes, for an automaton ([`RegionAutomaton`](../../../src/CORALean/HybridDynamics/Definitions/RegionAutomaton.lean), its runs
[`RegionAutomaton.system`](../../../src/CORALean/HybridDynamics/Operations/RegionAutomatonSystem.lean), the flow of a location [`RegionLocation.sys`](../../../src/CORALean/HybridDynamics/Operations/RegionLocationSystem.lean))
whose guards and invariants are polytopes or level sets ([`GuardRegion`](../../../src/CORALean/HybridDynamics/Definitions/GuardRegion.lean)).
[`RegionAutomaton.reachFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/RegionReachFloatOuter.lean) says of it (with the option
`checkFlow` for stays of positive length before a jump) what the two theorems above say: every
run up to `tFinal`, at its time. The options are [`RegionOptions`](../../../src/CORALean/HybridDynamics/Definitions/RegionOptions.lean). Its parts:

* a stay: [`NonlinearSys.FloatHessModel.polyTubeFloat`](../../../src/CORALean/HybridDynamics/Operations/PolyTubeFloat.lean),
  [`NonlinearSys.FloatHessModel.Encloses.polyTubeFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/PolyTubeFloatOuter.lean): steps of `alg` `'lin'` or `'poly'` from a
  polynomial zonotope, reduced as `post` does, proven for shorter runs too
  ([`linReachPolyLoopFloat_outer_of_le`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/LinReachPolyLoopFloatOuterOfLe.lean),
  [`linReachPolyAdaptivePassFloat_outer_of_le`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/LinReachPolyAdaptivePassFloatOuterOfLe.lean));
* a set outside of a region: [`GuardRegion.missFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardRegionMissFloat.lean),
  [`GuardRegion.missFloat_sound`](../../../src/CORALean/HybridDynamics/Theorems/GuardRegionMissFloatSound.lean), for a level set by the range of a function or an empty contraction;
* a window whose box touches the guard while the set does not: halved along its longest generator up to
  `split` times, every piece tested ([`Zonotope.allPieces`](../../../src/CORALean/ContSet/Zonotope/Float/Operations/AllPieces.lean),
  [`Zonotope.exists_box_of_allPieces`](../../../src/CORALean/ContSet/Zonotope/Float/Theorems/AllPiecesSound.lean)), for the miss and `checkFlow`;
* the cut: [`GuardRegion.cutFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardRegionCutFloat.lean), [`GuardRegion.cutFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardRegionCutFloatOuter.lean),
  for a level set `tightenDomain` and `intersect` on the box of the crossing;
* the jumps and the visit: [`setCrossingsFloat`](../../../src/CORALean/HybridDynamics/Operations/SetCrossingsFloat.lean), [`setCrossingsFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/SetCrossingsFloatOuter.lean),
  [`RegionLocation.visitFloat`](../../../src/CORALean/HybridDynamics/Operations/RegionLocationVisitFloat.lean), [`RegionLocation.visitFloat_enclosesStays`](../../../src/CORALean/HybridDynamics/Theorems/RegionLocationVisitFloatEnclosesStays.lean).

Not modelled: the specifications and the stop at the first violated one, and instant transitions (a guard
that is the full space), which CORA takes without a stay.

**`reach` — cora-issue account.** CORA's `aux_set_HA_inputs` (`postProcessing.m` l. 603-617) writes,
for a numeric `params.u`, `uloc{i} = repmat({params.u},numLoc,1);` where `uloc = repmat(...)` was
meant (the `params.U` branch and the simulate variants at l. 721-727 do it right). `i` is the
left-over index of the `params.U` loop, i.e. the last location when `params.U` is a cell (the
default), and the imaginary unit otherwise (an index error). With the default `U`, `uloc` has only
entry `numLoc` set, to a cell of `numLoc` copies of `u`, so `reach` gives the other locations
`params.u = []` and the last a cell instead of `u`. A user input `u` is not applied as given (read
from the source, not run). Formalized as the cell array entry by entry (`ulocCora`) beside the
intended one (`uloc`).


**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`dynamicsEncodingMILP` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for (clock, x) with the reset x+ = x + [0; 1] u at clock 1 and u = 5, the final state [2 5] of the run is infeasible (exit flag -2) and [2 0] is feasible. On the ring 1 -> 2 -> 3 -> 1 with x' = 1 and guards x = 10, 20, 30, the locations [1 3 3] are feasible on t = 0:1:2, with states [0 1 2]. With the guard x1 = 1, x2 <= 0, a run with x2 = 1 jumps: the locations [1 2 2] are feasible. A location with `transition()` errors: Dot indexing is not supported for variables of this type (confirmed).

**`isequal` — CORA.cpp's comparison.** The row stays out of scope as MATLAB code. For locations with linear flows and halfspace regions,
`true` of CORA.cpp's comparison is proved to mean the same object up to the tolerance, every number within it and each region
in the other one with its rows enlarged by it, and the same object without a tolerance:
[`StoredLocation.isequalListFloat_within`](../../../src/CORALean/HybridDynamics/Theorems/StoredAutomatonIsequalFloatWithin.lean) and
[`StoredLocation.isequalListFloat_exact`](../../../src/CORALean/HybridDynamics/Theorems/StoredAutomatonIsequalFloatExact.lean).
