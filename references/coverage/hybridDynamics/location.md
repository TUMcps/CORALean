# hybridDynamics/@location

CORA methods of `hybridDynamics/@location/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `Location`, `Transition`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `adaptOptions` | out-of-scope | n/a — matlab-runtime | struct-field plumbing over `options` and the `config_<class>_reach` lists |
| `calcBasis` | float | [`Location.calcBasisBox`](../../../src/CORALean/HybridDynamics/Operations/CalcBasisBox.lean), [`Location.calcBasisBox_orthogonal`](../../../src/CORALean/HybridDynamics/Theorems/CalcBasisBoxOrthogonal.lean), [`Location.calcBasisPcaFloat`](../../../src/CORALean/HybridDynamics/Operations/CalcBasisPcaFloat.lean) | route b — `Location.calcBasisBox` is generic over `Scalar 𝕋` with `ExactScalar 𝕋` (it places `0` and `1` only, which every float format holds exactly), computable, and the theorem is stated for it: the real value is the identity, orthogonal. `'pca'`: `Location.calcBasisPcaFloat`, the eigenvectors of `G Gᵀ` (generators of the reach sets, projected on a hyperplane guard, the 500 longest) from ten Jacobi sweeps, by decreasing eigenvalue. They are CORA's left singular vectors of `[-G, G]`, orthogonal only up to rounding; `Location.zonoGirardMemberFloat` adds the defect. `'flow'`: [`Location.calcBasisFlowFloat`](../../../src/CORALean/HybridDynamics/Operations/CalcBasisFlowFloat.lean), Gram-Schmidt of a linear flow's direction (`calcBasisFlowFloat_zonoGirardMember_mem`). CORA returns one basis per entry of `options.enclose`. |
| `checkFlow` | float | [`Location.checkFlow`](../../../src/CORALean/HybridDynamics/Definitions/CheckFlow.lean), [`Location.checkFlow_dropped`](../../../src/CORALean/HybridDynamics/Theorems/CheckFlowDropped.lean), [`Location.checkFlowCora`](../../../src/CORALean/HybridDynamics/Counterexamples/CheckFlowCora.lean), [`Location.checkFlowCora_drops_hit_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/CheckFlowCora.lean) · float: [`Location.checkFlowFloat`](../../../src/CORALean/HybridDynamics/Operations/CheckFlowFloat.lean), [`Location.checkFlowFloat_dropped`](../../../src/CORALean/HybridDynamics/Theorems/CheckFlowFloatDropped.lean), [`Location.IsTrajectory.not_strictly_inward`](../../../src/CORALean/HybridDynamics/Theorems/LocationIsTrajectoryNotStrictlyInward.lean), [`Location.mem_checkFlowFloat_of_jump`](../../../src/CORALean/HybridDynamics/Theorems/LocationMemCheckFlowFloatOfJump.lean), nonlinear: [`GuardRegion.inwardFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardRegionInwardFloat.lean), [`GuardRegion.inwardFloat_sound`](../../../src/CORALean/HybridDynamics/Theorems/GuardRegionInwardFloatSound.lean), [`Location.checkFlowNonlinearCora_drops_jump_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/CheckFlowNonlinearCora.lean) | Not an enclosure: a filter. Linear flow `ẋ = A x + B u + c₀ + E w` over zonotopes, its combined input bounded over `inputSet` (`inputSetFloat`), the supremum exactly by the support function (real) or rounded up by `Zonotope.boundDot` (float). cora-issue — CORA's `@location/checkFlow.m` adds the offset `sys.c` of a `linearSys` as an `n×1` vector where `c*sys.c` is meant, so a set whose flow points out can be dropped and a jump missed (`Location.checkFlowCora_drops_hit_counterexample`). For the bouncing ball `ẋ = (x₂, -g)`, `g ≥ 1`, guard `x₁ = 0`, it drops the box `[0, 1] × [-1, 1]`, which a run stays in while reaching the guard at `t = 1/g`, and `Location.checkFlow` keeps it (`Location.checkFlowCora_drops_hit_counterexample`). Float: drops only at a certified `< 0` (CORA: `≤ 0`). Details below. |
| `derivatives` | out-of-scope | n/a — matlab-runtime |  |
| `display` | out-of-scope | n/a — plotting/display |  |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `eventFcn` | out-of-scope | n/a — matlab-runtime | ODE event callback |
| `guardIntersect` | float | [`Transition.jumpIntersection`](../../../src/CORALean/HybridDynamics/Operations/JumpIntersection.lean), [`Transition.jumpIntersection_outer`](../../../src/CORALean/HybridDynamics/Theorems/JumpIntersectionOuter.lean) · float: [`Location.guardIntersectFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectFloat.lean), [`Location.guardIntersectFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectFloatOuter.lean) | float side is CORA's `'box'` method: each time-interval set boxed, cut to the invariant and the guard by `HPolytope.contractBox` (one pass of interval constraint propagation per row), the cuts not certified empty joined by their box hull |
| `guardIntersect_conZonotope` | float | [`Transition.jump_outer_conZonotope`](../../../src/CORALean/HybridDynamics/Theorems/JumpOuterConZonotope.lean) · float: [`ConZonotope.intersection`](../../../src/CORALean/ContSet/ConZonotope/Float/Operations/Intersection.lean), [`Transition.jumpFloat_outer_conZonotope`](../../../src/CORALean/HybridDynamics/Theorems/JumpFloatOuterConZonotope.lean) | route a — guard cut by the float `ConZonotope.intersection`, reset by float `mtimes` and `plus` of the zero-width box at `w`; outer where the real theorem is lossless at the cut. The guard intersection of the reach sets with a polytope guard, boxed per basis, is [`Location.guardIntersectPolytopeHFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectPolytopeHFloat.lean) (see `guardIntersect_polytope`) |
| `guardIntersect_hyperplaneMap` | float | [`Location.guardIntersectHyperplaneMap`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectHyperplaneMap.lean), [`Location.guardIntersectHyperplaneMap_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectHyperplaneMapOuter.lean), [`GuardMap.abstractionError`](../../../src/CORALean/HybridDynamics/Operations/AbstractionError.lean), [`GuardMap.abstractionError_outer`](../../../src/CORALean/HybridDynamics/Theorems/AbstractionErrorOuter.lean), [`GuardMap.hitPoint_add_eq`](../../../src/CORALean/HybridDynamics/Theorems/HitPointAddEq.lean), [`GuardMap.hitFactor_mem_Icc`](../../../src/CORALean/HybridDynamics/Theorems/HitFactorMemIcc.lean) · float: [`Location.guardIntersectHyperplaneMapFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectHyperplaneMapFloat.lean), [`Location.guardIntersectHyperplaneMapFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectHyperplaneMapFloatOuter.lean), [`GuardMap.abstractionErrorFloat`](../../../src/CORALean/HybridDynamics/Operations/AbstractionErrorFloat.lean), [`GuardMap.abstractionErrorFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/AbstractionErrorFloatOuter.lean) | Outer, for a linear location: a run from `x(0) ∈ R₀` on `nᵀx = d` at a time `t ≤ tmax` is, at `t`, in the returned set, for `η ≥ 1` Taylor terms; `none` where an interval of `Λ` it divides by holds `0` (CORA divides on). Partial: `aux_refinedIntersectionTime` (a second `reach` with the guard's halfspace as invariant and a tenth of the step) enters as its outputs `R₀` and `tmax`; cora-issue — CORA's `@location/guardIntersect_hyperplaneMap.m` loses summands of the error set and the generator slices of the quadratic map, and its coordinatewise `ψ` breaks the enclosure of the Hessians ([`GuardMap.hitHessianMatZono_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/HitHessianMatZono.lean)). Details below. |
| `guardIntersect_levelSet` | float | [`Location.guardIntersectLevelSetFloat`](../../../src/CORALean/HybridDynamics/Operations/LocationGuardLevelSetFloat.lean), [`Location.guardIntersectLevelSetFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/LocationGuardLevelSetFloatOuter.lean), [`Location.guardIntersectLevelSet`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectLevelSet.lean), [`Location.guardIntersectLevelSet_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectLevelSetOuter.lean), [`guardIntersectSolvable_subset`](../../../src/CORALean/ContSet/LevelSet/Real/Theorems/GuardIntersectSolvableSubset.lean), [`guardIntersectUnsolvable_subset`](../../../src/CORALean/ContSet/LevelSet/Real/Theorems/GuardIntersectUnsolvableSubset.lean), [`LevelSet.tightenDomainLinear_isContractor`](../../../src/CORALean/ContSet/LevelSet/Real/Theorems/TightenDomainLinearIsContractor.lean) | float: a state of a set on `f = 0` is in the result; box, CORA: the polyZonotope of `and_(guard, polyZonotope(I), 'approx')`; the result is the hull of the contracted boxes of the reach sets (steps 2-3), the guard enters through [1, Prop. 1/2] on that box, not as CORA's set. CORALean intersects the box with the guard by Kochdumper and Althoff (HSCC 2020) Prop. 1 (`guardIntersectSolvable`, a guard solvable for one variable) or Prop. 2 (`guardIntersectUnsolvable`, with its eq. (11) sign corrected) instead. cora-issue — CORA's `@levelSet/and_.m` never adds the mixed second-order terms with the last remaining variable, so the intersection of the guard can miss the term `x_1 x_2`. Not formalized: the Lean guard intersection does not reproduce this loop. Real layer, not float: no float contractor or float Taylor-model intersection exists. Details below. |
| `guardIntersect_nondetGuard` | float | [`Location.guardIntersectNondetFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectNondetFloat.lean), [`Location.guardIntersectNondetFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectNondetFloatOuter.lean) | float at zonotopes and a conZonotope guard, outer: a state of a reach set in the guard lies in the zonoBundle of basis-aligned cuts, for any bases: the parallelotope and each member carry the box of `(I - B Bᵀ) x` ([`Location.orthDefectFloat`](../../../src/CORALean/HybridDynamics/Operations/OrthDefectFloat.lean), [`Location.orthDefectFloat_mem`](../../../src/CORALean/HybridDynamics/Theorems/OrthDefectFloatMem.lean)), left out where `B Bᵀ` is exactly the identity. The reach sets are a non-empty list (no `interval.empty` start) and the bundle is returned even for one basis. The box of the cut drops the constraints (looser than CORA's linear programs). A polytope guard: [`Location.guardIntersectNondetHFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectNondetHFloat.lean), [`Location.guardIntersectNondetHFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectNondetHFloatOuter.lean); see the details below |
| `guardIntersect_pancake` | bound | [`NonlinearSys.WithSteps.guardIntersectPancake`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectPancake.lean), [`NonlinearSys.WithSteps.guardIntersectPancake_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectPancakeOuter.lean), [`NonlinearSys.pancakeScaled`](../../../src/CORALean/ContDynamics/NonlinParamSys/Definitions/PancakeScaled.lean), [`NonlinearSys.reparametrize`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/Reparametrize.lean), [`NonlinearSys.pancake_isTrajectory`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/PancakeIsTrajectory.lean) | union, CORA: one set; a union of the scaled time-point sets and of jumps from every member, outer for the classical run on the hyperplane, with the step `δ`, the scaled-system certificates and the guard orientation the caller's where CORA determines them. Outer: a state `x(t)` of a classical run on the guard `nᵀx = d`, `t ∈ [t_f, t_f + δ]`, with the run strictly on the invariant side up to `t_f`, is in the returned union, for any positive `p` of the parameter set. cora-issue — CORA's `@location/guardIntersect_pancake.m` l. 40 accepts every polytope as a guard (an or where an and is meant), so the failure moves to a dimension error instead of the intended `CORA:specialError`; Not formalized: the Lean `guardIntersectPancake` takes the hyperplane `nᵀx = d` as its guard. Details below. |
| `guardIntersect_polytope` | float | [`Location.guardIntersectPolytopeFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectPolytopeFloat.lean), [`Location.guardIntersectPolytopeFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectPolytopeFloatOuter.lean) | float at zonotopes and a conZonotope guard, outer: a state of a reach set in the guard lies in the zonoBundle whose member `i` is the box, in the basis `B_i`, of the union of the cuts `R_j ∩ guard` (`ConZonotope.intersection`), for any bases: the member carries the box of `(I - B Bᵀ) x` (`Location.orthDefectFloat`), left out where `B Bᵀ` is exactly the identity. The `box`, `pca` and `flow` methods differ only in the basis, a parameter here. CORA first encloses `R_j` by a polytope (`aux_conv2polytope`) and boxes the vertices of the cut; here the cut is of `R_j` itself and the box is of the cut, not of its vertices. The reach sets are a non-empty list and the bundle is returned even for one basis. The box of the cut drops the constraints. A polytope guard: [`Location.guardIntersectPolytopeHFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectPolytopeHFloat.lean), [`Location.guardIntersectPolytopeHFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectPolytopeHFloatOuter.lean); see the details below |
| `guardIntersect_zonoGirard` | float | [`Location.guardIntersectZonoGirard`](../../../src/CORALean/HybridDynamics/Definitions/GuardIntersectZonoGirard.lean), [`Location.guardIntersectZonoGirard_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectZonoGirardOuter.lean), [`Location.zonoGirardUpper_le`](../../../src/CORALean/HybridDynamics/Theorems/ZonoGirardUpperLe.lean) · float: [`Location.guardIntersectZonoGirardFloat`](../../../src/CORALean/HybridDynamics/Operations/GuardIntersectZonoGirardFloat.lean), [`Location.guardIntersectZonoGirardFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/GuardIntersectZonoGirardFloatOuter.lean), [`Location.zonoGirardUpperFloat`](../../../src/CORALean/HybridDynamics/Operations/ZonoGirardUpperFloat.lean), [`Location.zonoGirardUpperFloat_le`](../../../src/CORALean/HybridDynamics/Theorems/ZonoGirardUpperFloatLe.lean) | Outer only, at zonotopes, for any bases, orthogonal or not: a state of a reach set on the hyperplane lies in the bundle whose member `i` is `B zonotope(I)` of the box `I` of the cuts, plus the box `[-r, r]` of `(I - B Bᵀ) x` ([`Location.zonoGirardMemberFloat`](../../../src/CORALean/HybridDynamics/Operations/ZonoGirardMemberFloat.lean), [`Location.zonoGirardMemberFloat_mem`](../../../src/CORALean/HybridDynamics/Theorems/ZonoGirardMemberFloatMem.lean)). The box is left out where `B Bᵀ` is exactly the identity. A bundle of one member stays a bundle; the reach sets are a non-empty list. cora-issue — CORA's `aux_robustProjection` pins the interval of a basis column parallel to the guard normal at `gamma * n_ind` instead of `gamma / n_ind`, so for a non-unit normal the box holds no point of the hyperplane; The Lean enclosure leaves the pinning out; the counterexample theorems are in the Details, with witnesses `Location.robustProjectionCora_counterexample` and `Location.guardIntersectZonoGirardCora_counterexample`. Details below. |
| `instantReset` | float | [`Transition.reset`](../../../src/CORALean/HybridDynamics/Operations/Basic.lean), [`Transition.reset_image_subset`](../../../src/CORALean/HybridDynamics/Theorems/ResetImageSubset.lean) · float: [`Transition.jumpFloat`](../../../src/CORALean/HybridDynamics/Operations/JumpFloat.lean), [`Transition.jumpFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/JumpFloatOuter.lean) |  |
| `isemptyobject` | out-of-scope | n/a — matlab-runtime |  |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `location` | float | [`Location`](../../../src/CORALean/HybridDynamics/Definitions/Location.lean), [`Location.IsTrajectory.timeInterval_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuter.lean) · float: [`Location.timeIntervalFloat`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalFloat.lean), [`Location.IsTrajectory.timeIntervalFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuterFloat.lean) | route a — the float twin of the linked time-interval enclosure; the structure, CORA's `location` with its `contDynamics` a `linearSys` and its whole equation `ẋ = A x + B u + c + E w` (`Location.IsTrajectory`), the input and disturbance sets of `params.Uloc`/`params.Wloc` stored at the location. A stay is a run of the canonical form, its combined input `B u + c + E w` in `Location.inputSet` (`B U ⊕ c ⊕ E W`, CORA's `canonicalForm`; [`Location.IsTrajectory.linearSys`](../../../src/CORALean/HybridDynamics/Theorems/LinearEmbedding.lean), [`Location.inputSet_outer`](../../../src/CORALean/HybridDynamics/Theorems/InputSetOuter.lean), float [`Location.inputSetFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/InputSetFloatOuter.lean)), and the theorem that every state of a stay lies in the time-interval enclosure |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `potInt` | float | [`Location.potInt`](../../../src/CORALean/HybridDynamics/Operations/LocationPotInt.lean), [`Location.potInt_complete`](../../../src/CORALean/HybridDynamics/Theorems/LocationPotIntComplete.lean), [`Location.pinCrossingFloat`](../../../src/CORALean/HybridDynamics/Operations/PinCrossingFloat.lean), [`Location.potIntSwapCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/PotIntSwapCora.lean) | route b — generic over the guard and set representations and their `IsDisjoint` instance, computable; the pair scan only: every pair whose guard and set share a point is listed (a skipped pair is truly disjoint), a listed pair may still be disjoint. The separation test of a polytope guard against a box or a zonotope (`isDisjointPolytopeZonotope`, `step_disjointRows_sound`) reads the equality rows from both sides too, as `isIntersecting_` does, so a hyperplane guard lists only the sets that reach it; CORA's final swap is left out, and `Location.pinCrossingFloat` takes its place. cora-issue — `@location/potInt.m` replaces a lone hyperplane hit by the next time-point set if that lies on the guard, so a crossing earlier in the step is lost and an unsafe set of the next location is verified (`Location.potIntSwapCora_counterexample`). Details below. |
| `potOut` | float | [`Location.potOut`](../../../src/CORALean/HybridDynamics/Operations/LocationPotOut.lean), [`Location.potOut_outer`](../../../src/CORALean/HybridDynamics/Theorems/LocationPotOutOuter.lean) | route b — generic over the representation's `Intersection` and `IsDisjoint`, computable; outer: a state of a set in the invariant stays in the cut set, and the last set is dropped only when certified disjoint from the invariant. The `time` and `error` lists CORA truncates alongside are not modelled |
| `reach` | float | [`Location.soundVisitFloat_enclosesStays`](../../../src/CORALean/HybridDynamics/Theorems/LocationSoundVisitFloatEnclosesStays.lean), [`Location.timeInterval`](../../../src/CORALean/HybridDynamics/Operations/TimeInterval.lean), [`Location.timeIntervalInv`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalInv.lean), [`Location.timeIntervalSplit`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalSplit.lean), [`Location.IsTrajectory.timeInterval_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuter.lean), [`Location.IsTrajectory.timeIntervalInv_outer`](../../../src/CORALean/HybridDynamics/Theorems/TimeIntervalInvOuter.lean), [`Location.IsTrajectory.timeInterval_outer_split`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuterSplit.lean) · float: [`Location.reachFloat`](../../../src/CORALean/HybridDynamics/Operations/LocationReachFloat.lean), [`Location.IsTrajectory.reachFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/LocationReachFloatOuter.lean), [`Location.timeIntervalFloat`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalFloat.lean), [`Location.IsTrajectory.timeIntervalFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuterFloat.lean), [`Location.timeIntervalSplitFloat`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalSplitFloat.lean), [`Location.IsTrajectory.timeIntervalSplitFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/FlowOuterSplitFloat.lean), [`Location.timeIntervalInvFloat`](../../../src/CORALean/HybridDynamics/Operations/TimeIntervalInvFloat.lean), [`Location.IsTrajectory.timeIntervalInvFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/TimeIntervalInvFloatOuter.lean) | the float cut to the invariant goes through a box (`Zonotope.interval`, then `HPolytope.contractBox` by the invariant's rows), coarser than the zonotope where no row cuts; `Location.reachFloat` is a stay of up to `tFinal` by `LinearSys.reachFloatInput` at the location's canonical form, its input set `inputSetFloat` (`B U ⊕ c ⊕ E W`, CORA's `canonicalForm`), as CORA's `linearSys/reach` runs on `canonicalForm`. cora-issue — CORA's `@location/reach.m` computes the jump time from the whole reach set `R` instead of the row `R(i)`, so a split location that meets a guard stops with a MATLAB error. Formalized as printed for the lower end of the `m`-th time interval (`Location.jumpTimeMinCora`, `none` the error), with a theorem for two rows (read from the source, not run) ([`Location.jumpTimeMinCora`](../../../src/CORALean/HybridDynamics/Counterexamples/LocationReachJumpTimeCora.lean), [`Location.jumpTimeMinCora_crash`](../../../src/CORALean/HybridDynamics/Counterexamples/LocationReachJumpTimeCora.lean)). Details below. |
| `simulate` | — | — | R-CTSIM: calls the continuous `simulate` (`ode45` or `ode15s`). cora-issue — CORA's `@location/simulate.m` (l. 122) calls `evaluate(reset,x)` without the input, so `B u` of a reset is taken as zero and no message is given. No Lean witness, `simulate` calls `ode45` (R-CTSIM) (run in MATLAB, see Details) |

## Details

**Polytope guards — float.** The benchmarks' guards are polytopes: hyperplanes (an equality row)
and windows (inequality rows). `ConZonotope.intersectHPolytope` is CORA's `polytope/and_` with a
constrained zonotope (`aux_and_conZonotope`), except that each inequality `aᵀx ≤ b` stays an
inequality `aᵀGβ ≤ b - aᵀc` on the coefficients, widened by the carrying error and the error box,
where CORA adds a fresh factor whose range comes from a linear program; an equality row enters as
its two halves. `Location.guardIntersectNondetHFloat` cuts the parallelotope with it,
`Location.guardIntersectPolytopeHFloat` each reach set, and the cut is boxed per basis by
`ConZonotope.box`, which keeps the constraints as CORA's `interval(B'*cZ)` does: `intervalTight`
with `k` Fourier-Motzkin passes, `intervalCert` from dual certificates, or the intersection of the
two (`ConZonotope.BoxMethod`). Both are outer for any bases (the defect box of `Location.orthDefectFloat`); the oracle takes `fmPasses`
for `k` and `box` (`"fm"`, `"cert"`, `"both"`) for the method.

**`potInt` — the swap for the time-point set.** Where a hyperplane guard is hit by one set only and the
time-point set after it touches the guard up to a tolerance, `potInt` replaces the time-interval set by
that time-point set. A touch says nothing about the crossings before it. Take
`ẋ₁ = x₂, ẋ₂ = x₃, ẋ₃ = 0` from the point `(1, -3, 4)`, the guard `x₁ = 0` and the step `1`: then
`x₁(t) = 1 - 3t + 2t²`, which is `0` at `t = 1/2` and at `t = 1`. The set at `t = 1` touches the guard, so
the crossing at `t = 1/2`, where `x₂ = -1`, is replaced by the one at `t = 1`, where `x₂ = 1`, and the run that
jumps first is lost. The tolerance alone loses runs too: for `ẋ₁ = -2.4e-10, ẋ₂ = 1` from `(1.5e-10, 0)` the
crossing is at `t = 0.625`, and the set at `t = 1` is within `1e-10` of the guard.
[`Location.pinCrossingFloat`](../../../src/CORALean/HybridDynamics/Operations/PinCrossingFloat.lean) keeps the purpose, a clock that reaches its
bound at a step, and proves it: a flow that moves along the normal at least with the speed `m > 0` and
is within `e` of the hyperplane at a step time crosses it within `e / m` of that time
([`Location.pinCrossingFloat_outer`](../../../src/CORALean/HybridDynamics/Theorems/PinCrossingFloatOuter.lean)). In the first example the speed has no
sign, in the second one `e / m` is no small part of the step, and both crossings keep their sets. The
first run is the counterexample `Location.potIntSwapCora_counterexample`; both were reproduced in CORA.cpp.

**`potInt` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `reach` of the first run with the unsafe set `x₂ ≤ -0.5` in the next
location returns `verified = 1` at step 1 (that location is entered at `t = 1` with `x₂ = 1`) and `0` at step
0.4 (entered with `x₂` in `[-1.133, -0.6]`).

**`checkFlow` — what the theorem says.** The theorem is that a dropped set has no outward flow on
its projection onto the hyperplane (`c·(A p + B u + c₀ + E w) ≤ 0` for the projection `p` of every
state, every input `u ∈ U` and every disturbance `w ∈ W`), a statement about the projection, not
about the set. A kept set is only one the test did not certify.

**`checkFlow` — the crossing lemma and the strict test.** `Location.IsTrajectory.not_strictly_inward`:
a stay of length `τ > 0` inside `{y | c·y ≤ d}` that ends on `{y | c·y = d}` has no `b < 0` with
`c·(A x(τ) + B u(s) + c₀ + E w(s)) ≤ b` for all `s ≤ τ` (inputs and disturbances only measurable, so
the proof integrates over a short interval before `τ` instead of differentiating). The end state is
its own projection, so a dropped set (`Location.checkFlowFloat_dropped`: one `b < 0` bounds the flow
at the projection of every state for every input) cannot hold it: `Location.mem_checkFlowFloat_of_jump`.
CORA's drop at `sup ≤ 0` is not sound for a tangential touch: for `ẋ₁ = 0`, invariant `x₁ ≤ 0`,
guard `x₁ = 0`, the run that stays at `x₁ = 0` and jumps at `t > 0` has `sup = 0`, the set is dropped
and the jump missed. So CORA.cpp must drop only when the rounded-up supremum is certified `< 0`
(`ltStrict`), keeping a set at `sup ≥ 0`; for any other value the two agree. A run that jumps at
once, from a state on the guard, is not covered when `checkFlow` is on: the lemma needs `τ > 0`
(the queue's runs are `IsRunUntilDwell`, positive dwell time at every jump).

**`checkFlow` — cora-issue account.** CORA's `@location/checkFlow.m`, subfunction
`aux_flowInDirection`, bounds the flow component along the guard normal `c` (a row vector) of a
`linearSys` by `flow = cA*cen + (cA*G)*I + (c*sys.B)*interval(params.U) + sys.c` and tests
`res = supremum(interval(flow)) > 0`. The last term is `sys.c`, the `n×1` offset of the system,
where `c*sys.c` is meant (the fast test above it, through `getfcn`, does project it): a scalar plus
an `n×1` vector is an `n×1` interval, `res` is a vector of Booleans, and `if res` in the caller
holds only if all entries are positive. For `n > 1` and `sys.c ≠ 0` the entries differ, so a set
whose flow does point out can be dropped (read from the source, not run). It propagates to hybrid
reach: `@location/guardIntersect.m` calls `checkFlow` on every group of time-interval sets meeting a
hyperplane or level-set guard, under any `guardIntersect` option, and skips the group when nothing
is kept, so `hybridAutomaton/reach` (and the parallel one) can miss a jump and every state after it.
Typical trigger: a constant term with a negative entry, as the bouncing ball's `sys.c = [0; -g]`.

**`checkFlow` — the Lean witness.** Formalized with the offset projected on `c` with the rest of the
flow. Lean witness: `Location.checkFlowCora` transcribes the linear branch (vector comparison and
fast test, the `'pca'` box step left out). `Location.checkFlowCora_drops_hit_counterexample`: at
`g ≥ 1`, guard `x₁ = 0`, CORA drops the box `[0, 1] × [-1, 1]` (center flow `0`, entries
`(1, 1 - g)`), yet the run from `(1/(2g), 0)` stays in it and reaches the guard at `t = 1/g`, and
the tree's `checkFlow` keeps it. Here the offset enters through the combined input set
`inputSet = B U ⊕ c ⊕ E W`, projected on `c` with the rest.

**`checkFlow` — not modelled.** CORA's `'pca'` box reduction before the supremum is omitted (it only
loosens the test). The orientation of the normal by the invariant (`aux_adaptGuard`) is the
caller's for `checkFlowFloat`. In the queue it is `Location.guardOrientFloat?`: the side is read off
a row of the invariant equal to `±` the guard normal with a bound certified (`HPolytope.inHalfspace`,
sound by `HPolytope.inHalfspace_sound` and `Location.guardOrientFloat?_sound`), where CORA tests
the center of the first reach set; with no such row the group is not filtered. The normal is not
normalised (a unit one agrees with CORA).

**`checkFlow` — nonlinear flow and level sets.** `GuardRegion.inwardFloat` is the test for a nonlinear
flow, a guard and an invariant each a polytope or a level set. The function `h` that orients the guard
is a row or a constraint of the invariant whose opposite is one of the guard's, so `h ≤ 0` before the
jump and `h = 0` at it. The growth `∑ⱼ ∂h/∂xⱼ fⱼ(x, u)` is bounded over the box of the set contracted
to `h = 0` and over the inputs
([`flowUpFloat`](../../../src/CORALean/ContDynamics/NonlinearSys/Operations/FlowUpFloat.lean),
[`flowUpFloat_sound`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/FlowUpFloatSound.lean)),
and the set is dropped below zero only
([`IsFlow.not_inward`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/IsFlowNotInward.lean)).
CORA takes Taylor models over a `'pca'` box in place of the interval extension.

**`checkFlow` — the orientation in CORA.** `aux_adaptGuard` and `aux_getOutside` turn the guard by whether
the center of the first reach set lies in the invariant. A set may reach beyond another row of the
invariant so that its center violates it; then the normal is turned inward and every set that flows
out is dropped (`Location.checkFlowNonlinearCora_drops_jump_counterexample`, part 1, with the exact
supremum of the flow). Part 2 is the drop at a supremum of zero: a run that slides along the guard.

**`checkFlow` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).
The two drops for a nonlinear flow were run: `checkFlow` returns `res = 0` for both sets of
`Location.checkFlowNonlinearCora_drops_jump_counterexample`.

**`guardIntersect_hyperplaneMap` — the real statement, continued.** `aux_systemParams`'s `B U + c`
is `inputSet`, which adds `E W` (`params.W`, zero by default in CORA). The `nonlinearSys` branch of
`aux_systemParams`, reduction techniques other than `'girard'` and the guard's extra inequality
constraints (the theorem is for the hyperplane, which holds the guard) are not modelled.

**`guardIntersect_hyperplaneMap` — cora-issue, the two slips.** CORA's
`@location/guardIntersect_hyperplaneMap.m` has two slips against its reference (Althoff and Krogh,
HSCC 2012). `aux_abstractionError` computes the first term of the error set, the sum over
`i = 2:order` of `M (tmax^(i-1) R0 - th^(i-1) xi)` (eq. (13)), as `err1 = M * (...)` inside the
loop, an assignment where the other two terms use `err2 = err2 + ...`, so only the last summand
survives. `aux_taylorSeriesParam` fills the generator slices of the quadratic map `Q{i}` with
`g_Q(:,:,i) = ...` and `g_Q_rad(:,:,i) = ...` inside `for iGen = 1:gens`, indexing by the output row
`i` instead of `iGen`, so the generators overwrite one slice and the others stay zero (read from the
source). Formalized as the code means: `GuardMap.abstractionError` keeps every summand of
`err1`, `GuardMap.hitHessianMatZono` gives each generator its slice, and
`Location.guardIntersectHyperplaneMap_outer` is proved for that.

**`guardIntersect_hyperplaneMap` — cora-issue, the two slips, continued.** The first slip loses
guard hits. Take `ẋ = Ax`, `A` the shift of `ℝ³` (`A³ = 0`), no inputs, `R₀ = {(0, 0, 1)}`,
`taylorTerms = 3`, `tmax = 2`. CORA's printed error set (`GuardMap.abstractionErrorCora`, `err1`
overwritten) is `{0}`
([`GuardMap.abstractionErrorCora_eq_zero`](../../../src/CORALean/HybridDynamics/Counterexamples/AbstractionErrorCoraEqZero.lean))
and misses the error `(1, 0, 0)` of the run at `t = 2`
([`GuardMap.abstractionErrorCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/AbstractionErrorCoraMisses.lean)).
The map with it (`Location.guardIntersectHyperplaneMapCoraErr`) returns the one point `(1, 2, 1)`
for every reduction order, while the run hits `x₂ = 2` at `(2, 2, 1)`
([`Location.guardIntersectHyperplaneMapCoraErr_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/GuardIntersectHyperplaneMapCoraErr.lean)).
The start set is a point, so CORA's coordinatewise `ψ` and slice indexing coincide with the repaired
ones there.

**`guardIntersect_hyperplaneMap` — cora-issue, coordinatewise `ψ`.** CORA's
`@location/guardIntersect_hyperplaneMap.m`, `aux_taylorSeriesParam`, encloses `Θ/Λ` coordinate by
coordinate (`psi_int = Theta_int/Lambda_int`, `psi_c = center(psi_int)`, `psi_g = rad(psi_int)`) and
builds each matrix zonotope `Q{i}` with the one generator `c(i)(−psi_g 2Υᵀ)`, whose single factor
scales every coordinate of `psi_g` together. That is the form of Althoff and Krogh (HSCC 2012)
`Prop. 3` whose enclosure of the Hessians `Q⁽ⁱ⁾(x₀)` fails with coordinatewise intervals ([the
paper's page](../../2012/althoff-hscc-avoiding-intersection.md),
`GuardMap.hitHessianMatZono_counterexample`). Whether CORA's returned set still holds every guard
hit is open: the soundness proof needs `Θ(ξ)/Λ(ξ) = ψ_c + κψ_g` with one `κ` at the center `ξ`,
which the coordinatewise box does not give, and no counterexample to the final set is known (read
from the source, not run). Formalized with the one-factor enclosure `ψ_c = −n − τ_cΥᵀ`,
`ψ_g = −τ_gΥᵀ` from an interval `τ_c ± τ_g` of `τ = (d − nᵀx)/Λ(x)`, for which
`Location.guardIntersectHyperplaneMap_outer` holds.

**`guardIntersect_hyperplaneMap` — formalized, line by line.** Formalized with the one-factor
`ψ_c = −n − τ_cΥᵀ`, `ψ_g = −τ_gΥᵀ` from an interval of `τ = (d − nᵀx)/Λ(x)`, both slips repaired,
one `let` per line of the code: `b` of [Prop. 1](../../2012/althoff-hscc-avoiding-intersection.md)
at `th = tmax/2`, `R₀` reduced by Girard's method, `res1 = k ⊕ L(R₀ ⊖ c) ⊕ ½[φ̲, φ̄] R_quad`
(`GuardMap.hitHessianMatZono`, `Zonotope.quadMapMatZono`), `res2 = I(AR₀ ⊕ b) ⊕ E` with `E` the
abstraction error (`aux_abstractionError`, with uncertain inputs), the interval products as CORA's
`interval/mtimes`, Girard reduction and `projectOnHyperplane` onto the normalized hyperplane.

**`guardIntersect_hyperplaneMap` — float layer.** route a: the same steps at float zonotopes, each
rounded quantity an interval or a set. `b` is the lower end of the box `GuardMap.sdcInputFloat`, and
`t(b − b̲)` is added to the error. `k`, `L` and the `Q⁽ⁱ⁾` entries are enclosed at the center
(`GuardMap.hitPointFloat`, `GuardMap.hitJacobianFloat`, `GuardMap.hitHessianMatZonoFloat`). The
float `Zonotope.quadMapMatZono` runs at interval-matrix centers. The ranges of `Λ` and `τ` come from
the float `Zonotope.halfspaceRange` over `R₀red ⊖ ξ ⊕ ξ` (which holds the stored center even when
the error box does not hold `0`). The abstraction error's `W` is the float
`MatExp.expRemainderBound` at a bound of `‖tmax A‖` (not CORA's unverified `expm`). Finally `n/‖n‖`
and `d/‖n‖` are boxes projected onto by `ContSet.projectOnHyperplaneIntervalFloat`. The same outer
theorem, `none` also where a float test (`‖tmax A‖ ≤ (η + 2)/2`, `Λ²` and `‖n‖` certified positive)
fails.

**`guardIntersect_hyperplaneMap` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for `x' = [-1 -4;4 -1] x` from `zonotope([2;1], 0.15 [1 0.5;0 1])` to the guard x1 = -1 with timeStep 0.02 and `guardIntersect = 'hyperplaneMap'`, sampled runs cross at x2 in [0.5357, 1.2639] and CORA's set in the next location is [0.5878, 1.3108], so it misses the runs below 0.5878. With both slips repaired (`g_Q(:,:,iGen)`, `err1 = err1 + ...`) the set is [0.2548, 1.6495]; with the slice index alone it stays at [0.5851, 1.3134] (confirmed).

**`guardIntersect_levelSet` — steps 2-3 and the outer statement.** Steps 2-3 as CORA: the reach
sets' boxes, each tightened by a contractor (`tightenDomain`; its `'linear'` one is
`LevelSet.tightenDomainLinear`, and the identity covers CORA's `try` failing for a `<=` guard), and
their hull by `Interval.or`. Outer: a point of a reach set's box on the guard `g(x) = 0` lies in the
hull and on the guard, for any contractor of `g` (`guardIntersectLevelSet_outer`), and Prop. 1 or 2
on the hull holds it (`guardIntersectSolvable_subset`, `guardIntersectUnsolvable_subset`). Composed
by the two theorems' statements, `I ∩ guard`.

**`guardIntersect_levelSet` — partial.** Partial: one equality constraint (CORA's level set may
stack several), the reach sets enter as their boxes (`interval(R{i})`, each representation's own
conversion), and the Taylor expansion of Prop. 1/2 is data with its enclosure as hypothesis.

**`guardIntersect_levelSet` — cora-issue account.** CORA's `@levelSet/and_.m`, subfunction
`aux_polyZonotopeSolvable`, builds the quadratic part of the guard's solved form over the `n-1`
remaining variables: it allocates `(n-1)/2 + (n-1)^2/2` generators, one per pair `i ≤ j`, but the
cross-term loop runs `for j = i+1:n-2`, so every mixed term
`r_i r_{n-1} (hess(i,n-1) + hess(n-1,i))` with the last remaining variable is never added, and its
slots stay zero. The Lagrange remainder `rem` only bounds the third-order terms, so nothing encloses
the dropped second-order terms. With two remaining variables the loop is empty and the `x_1 x_2`
term of a guard such as `x_3 + x_1 x_2 = 0` is lost (read from the source, not run). Not formalized:
the Lean guard intersection (`LevelSet/Real/Operations/GuardIntersectSolvable.lean`) takes the
Taylor data as hypotheses and does not reproduce this loop.

**`guardIntersect_levelSet` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`guardIntersect_pancake` — time scaling.** Time scaling of Kochdumper and Althoff, one `let` per
step of the code: the scaled system `F = ((nᵀx − d)/p) f` (`aux_scaledSystem`; CORA writes it to a
file with `matlabFunction`, here it is the function), its reach by
`NonlinParamSys.WithSteps.reachUnion` (`aux_reachTimeScaled`), a jump of the original system from
the result (`aux_jump`) and `projectOnHyperplane`.

**`guardIntersect_pancake` — the proof.** The proof is the time-reparametrization lemma
(`reparametrize`: under `τ(t) = ∫₀ᵗ 1/g(x)`, `σ = τ⁻¹`, the run before `t_f` is a run of `g f` over
the same states), the constant-parameter reach theorem, the original system's reach over `[0, δ]`
from the member holding `x(t_f)` and the fixed points of the projection.

**`guardIntersect_pancake` — the hit point.** Hit-point issue, disclosed: the scaled run never
reaches the guard (`g → 0`, the scaled clock diverges at the hit), so the guard point is in the
result through the jump and not through the scaled reach. The theorem assumes CORA's run-time
checks, that the scaled horizon is the clock at `t_f` (`τ(t_f) = tScaled`) and that the hit falls in
the jump window `[t_f, t_f + δ]` (otherwise CORA throws `Pancake approach failed!` or misses it),
and that the run extends to `t_f + δ`. For a first hit `t*` and `δ > 0`, `t_f = max 0 (t* − δ)`
meets both. `maxDist` only has to make the parameter set (`scaled.P`, CORA's `paramInt`) hold a
positive value: soundness holds for every positive `p`, `maxDist` is for tightness.

**`guardIntersect_pancake` — departures from CORA.** Departures: the guard is oriented by the caller
(CORA flips the halfspace when it holds the center of `R0`). The scaled reach is the union of its
time-point sets over `[0, tScaled]` and the jump runs from every member (CORA: the last time-point
set, stopped at the specification), so the result is a union, outer where CORA's is one set. The
step `δ` (the bisection or growth loop of `aux_jump`) and the scaled system's certificates are the
caller's. `none` where a reach fails. Real layer, not float. A linear location enters through
`LinearSys.nonlinearSys`.

**`guardIntersect_pancake` — cora-issue account.** CORA's `@location/guardIntersect_pancake.m` l. 40
throws unless `isa(guard,'polytope')` OR-ed with `representsa_(guard,'conHyperplane',1e-12)` holds,
an or where an and is meant, so every polytope is accepted. The message ("only supports guards given
as polytope objects that represent constrained hyperplanes") asks for both. A polytope that is no
hyperplane then goes on. `P = polytope(guard.Ae,guard.be)` keeps only the equality rows and reads
them as inequalities, and `aux_scaledSystem` builds `g = (P.A*x - P.b)./p` (l. 87) as a vector times
`f(x,u)` (`F`, l. 100). With no equality row `g` is an empty vector, since the constructor gives
`Ae` of size `0×n`, and with several rows it has one entry each. So the failure moves to a dimension
error in the scaling or the system construction instead of the intended `CORA:specialError`. Not run
in MATLAB, and no wrong set is shown: the consequence is read as an error path, not a wrong reach
set.

**`guardIntersect_pancake` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`reach` — cora-issue account.** CORA's `@location/reach.m` loops `for i=1:size(R,1)` over the rows
of the reach set (several when the sets are split: `reachSet.initReachSetExact` returns one row per
parallel set, as `@hybridAutomaton/reach.m` l. 155-156 reads them) and uses `R(i)` throughout, but
computes the jump time
`tMin = infimum(R.timeInterval.time{minInd(j)}); tMax = supremum(R.timeInterval.time{maxInd(j)}) + ..`
(l. 76-79; `R.timePoint.time{..}` in the else branch) from the whole `R`. For `size(R,1) > 1` and a
guard hit `R.timeInterval` is a comma-separated list and the indexing `.time{..}` errors in MATLAB.
With one row it is harmless. A split nonlinear location that meets a guard stops, so
`hybridAutomaton/reach` does not return. A MATLAB error, not a wrong value.

**`reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`guardIntersect_zonoGirard` — cora-issue account.** CORA's
`@location/guardIntersect_zonoGirard.m`, `aux_robustProjection`, handles a basis column parallel to
the hyperplane normal `n` (`D' * n` has one nonzero entry `n_ind`) by setting the interval in that
coordinate to `gamma * n_ind`. The guard is `n x = gamma`, so the coordinate of the unit column
`D(:,ind)` is `gamma / n_ind`, which is `gamma * n_ind` only if `n_ind = ±1`, that is for a unit
normal. The guard polytope is not normalized on the way in (neither `guardIntersect` nor the
`polytope` constructor does it), so for `guard.Ae = 2*e₁` and `gamma = 4` the box is pinned at `8`
where the hyperplane is at `x₁ = 2` (read from the source, not run).

**`guardIntersect_zonoGirard` — the Lean model.** Modelled as printed, the box for `D = 1`,
`n = (2, 0)`, `gamma = 4` holds no point of `x₁ = 2`
(`Location.robustProjectionCora_counterexample`), and the enclosure with it, for the basis `eye` of
`'box'`, holds no state of the hyperplane for any reach sets
(`Location.guardIntersectZonoGirardCora_counterexample`; the cut by the dual bound, no
`aux_tightenSet`). Omitted here, where it can only narrow the box.

**`guardIntersect_zonoGirard` — the witnesses.** Witness:
[`Location.robustProjectionCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/RobustProjectionCora.lean)
models `aux_robustProjection` as printed
([`Location.robustProjectionCora`](../../../src/CORALean/HybridDynamics/Counterexamples/RobustProjectionCora.lean))
and shows that for `D = 1`, `n = (2, 0)`, `γ = 4` its box holds no point of the hyperplane `x₁ = 2`,
whatever the bounds.
[`Location.guardIntersectZonoGirardCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/GuardIntersectZonoGirardCora.lean)
lifts it to the enclosure
([`Location.guardIntersectZonoGirardCora`](../../../src/CORALean/HybridDynamics/Counterexamples/GuardIntersectZonoGirardCora.lean),
the dual bound for the cut, without `aux_tightenSet`) with the basis `1` that `calcBasis` returns
for `'box'`: no state of the hyperplane lies in it, for any reach sets.

**`guardIntersect_zonoGirard` — what is omitted.** Also omitted: `aux_tightenSet` (the cut back by
the guard's inequality constraints) and the empty-basis test that makes CORA return `[]` (an empty
cut is an interval with `inf > sup`).

**`guardIntersect_zonoGirard` — the cut.** The cut `[m, M]` along a basis column is not CORA's scan
and bisection of the sorted generators (`aux_bound_intersect_2D`, [Girard and Le
Guernic](../../2008/girard-hscc-zonotope-hyperplane.md) `Alg. 3` and `Alg. 4`, not formalized) but
the Lagrangian dual of the same linear program, minimised over the generators' slopes, proved to
bound the cut (and equal to it by linear-programming duality, not proved).


**`guardIntersect_zonoGirard` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`simulate` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for (clock, x) with x' = 0, the reset `linearReset(eye(2),[0;1],[0;0])` at clock 1 and u = 5, `simulate` of the automaton ends in [2 0], expected [2 5] (confirmed).

**`isequal` — CORA.cpp's comparison.** The row stays out of scope as MATLAB code. For linear flows and halfspace regions, the transitions in any order,
`true` of CORA.cpp's comparison is proved to mean the same object up to the tolerance, every number within it and each region
in the other one with its rows enlarged by it, and the same object without a tolerance:
[`StoredLocation.isequalFloat_within`](../../../src/CORALean/HybridDynamics/Theorems/StoredLocationIsequalFloatWithin.lean) and
[`StoredLocation.isequalFloat_exact`](../../../src/CORALean/HybridDynamics/Theorems/StoredLocationIsequalFloatExact.lean).
