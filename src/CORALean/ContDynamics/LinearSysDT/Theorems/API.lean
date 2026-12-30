module

public import CORALean.ContDynamics.LinearSysDT.Theorems.BackReachExistsOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.BackReachForallInner
public import CORALean.ContDynamics.LinearSysDT.Theorems.BackReachSetExistsExactIsTrajectory
public import CORALean.ContDynamics.LinearSysDT.Theorems.BackReachSetExistsExactPreimage
public import CORALean.ContDynamics.LinearSysDT.Theorems.BackReachSetForallExactIsTrajectory
public import CORALean.ContDynamics.LinearSysDT.Theorems.CheckLeastSquaresSound
public import CORALean.ContDynamics.LinearSysDT.Theorems.CheckArxModelSound
public import CORALean.ContDynamics.LinearSysDT.Theorems.ComputeGOFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ComputeGOOutput
public import CORALean.ContDynamics.LinearSysDT.Theorems.ComputeGOState
public import CORALean.ContDynamics.LinearSysDT.Theorems.ConformCertifiedSound
public import CORALean.ContDynamics.LinearSysDT.Theorems.DiscretizeToLinearSys
public import CORALean.ContDynamics.LinearSysDT.Theorems.ErrMatFloatMem
public import CORALean.ContDynamics.LinearSysDT.Theorems.ExpIntegralToLinearSys
public import CORALean.ContDynamics.LinearSysDT.Theorems.FalsifyExactSound
public import CORALean.ContDynamics.LinearSysDT.Theorems.GeneralOutputFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.HeldToIsTrajectory
public import CORALean.ContDynamics.LinearSysDT.Theorems.HoldsOfCheck
public import CORALean.ContDynamics.LinearSysDT.Theorems.HoldsOfOutput
public import CORALean.ContDynamics.LinearSysDT.Theorems.HoldsOfReach
public import CORALean.ContDynamics.LinearSysDT.Theorems.HoldsOfSeparating
public import CORALean.ContDynamics.LinearSysDT.Theorems.IdentifyCandidateFit
public import CORALean.ContDynamics.LinearSysDT.Theorems.IdentifyLeCandidate
public import CORALean.ContDynamics.LinearSysDT.Theorems.IsCanonicalTrajectoryIsTrajectoryCanonical
public import CORALean.ContDynamics.LinearSysDT.Theorems.IsConformDynOfModel
public import CORALean.ContDynamics.LinearSysDT.Theorems.IsTrajectoryCanonical
public import CORALean.ContDynamics.LinearSysDT.Theorems.IsTrajectoryStateEq
public import CORALean.ContDynamics.LinearSysDT.Theorems.MemSimulateBoxIn
public import CORALean.ContDynamics.LinearSysDT.Theorems.MemSimulateFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.NotHoldsOfSimulate
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveCznCoraFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveDataCoraFloatMem
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveIntervalCoraFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveIntervalFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObservePropagationCoraFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObservePropagationFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveStepOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveStripBasedCoraFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveStripBasedOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.OutputOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachBigO
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachBigOConZonotope
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachFloatSubsetReachSetExactAddError
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachFloatZeroMemError
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachInnerFloatInner
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOneOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOrderLe
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOrderLeConZonotope
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOrdersConstEqReach
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOrdersOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachOuterOn
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachSetExactConvex
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachSetExactInnerOfOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachSetExactIsCompact
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachSetExactOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachSetExactSubsetReach
public import CORALean.ContDynamics.LinearSysDT.Theorems.ReachUnionOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.Real.API
public import CORALean.ContDynamics.LinearSysDT.Theorems.SimulateIsTrajectory
public import CORALean.ContDynamics.LinearSysDT.Theorems.SimulateMemReach
public import CORALean.ContDynamics.LinearSysDT.Theorems.SimulateMemSimulateBoxFloat
public import CORALean.ContDynamics.LinearSysDT.Theorems.StripWidthsCoraFloatLe

/-!
# What `LinearSysDT` guarantees

That `reach` contains every trajectory, and what checking a specification on
it then buys. `ReachOneOuter` is its step alone, which a closed loop takes
instead. `ReachSetExact` is what `reach` encloses, exactly; its theorems bound it
and, convex and compact, let an enclosure be inverted — which is what
`ReachSubsetReachSetExactAddError` and `ReachInnerInner` do, with `reachSetExact` on the
*right*, and `ReachInnerRepInner` is that at a zonotope. The `Reduced` four are
the same with the error reduced at every step, sound because it is *added* to
the exact set. `BackReachForall` sits inside `BackReachSetForallExact`, inner and
only at `Zonotope`; `BackReachExists` is outer instead, at `Plus, Mtimes`.

`OutputOuter` and `HoldsOfOutput` pair an `OutputEq` with the run.
`HeldToTrajectory` and `ReachHeldOuter` are the zero-order-hold case, closed form.
`SimulateTrajectory` and `SimulateMemReach` sample one run into `reach`;
`NotHoldsOfSimulate` is the point, falsifying what an enclosure cannot.
`ReachOrderLe` and `ReachBigO` are `reach`'s size, `reduce` keeping it bounded; the
`ConZonotope` pair restate both, and the float three restate `ReachSubsetReachSetExactAddError`
against three bounds, `ReachInnerFloatInner` composing it as `ReachInnerInner` does.
`ReachOrdersOuter` and `ReachOrdersConstEqReach` carry `reach_outer` to a
per-step sequence, recovering `reach` at a constant one; `Real/` holds what
needs ℝ, the reduced-error transfer and the `ClosedBall` bounds among them.
-/
