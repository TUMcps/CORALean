module

public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.EqOfInit
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.HoldsOfCheck
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.HoldsOfOutput
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.HoldsOfReach
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.NotHoldsOfSimulate
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.OfFullIsTrajectoryIff
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.OutputOuter
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.ReachOuter
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.ReachSetExactOuter
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.ReachSetExactSubsetReach
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.ReachUnionOuter
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.Real.API
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.SimulateMemReach
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.SimulateMemSimulateBoxFloat
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.SimulateIsTrajectory
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.IsTrajectoryLinear
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.IsTrajectoryOfMap
public import CORALean.ContDynamics.NeurNetContrSysDT.Theorems.SwitchedReachPolyFloatOuter

/-!
# What a network in the loop guarantees

`ReachOuter` is the composition of the two halves, `HoldsOfReach` what checking
a specification on it buys, and `TrajectoryLinear`/`TrajectoryOfMap`/`EqOfInit` the reading of a
run at a linear plant that a determined input forces: a sequence stepping by `map` under the
external input, settled by where it started and that input.

`ReachSetExactOuter`/`ReachSetExactSubsetReach` restate `ReachOuter` on the reachable
set; `Real/` bounds its generator count at `𝒵`, `ReachOrderLe` only holding at ℝ.

`OutputOuter`/`HoldsOfOutput` are those two at an `OutputEq`, read at the
controller's own enclosure of its part of the input, with the external inputs `U_ext`.

`SimulateTrajectory`/`SimulateMemReach` are `simulate` sampling one run and
landing inside `reach`, with two obligations rather than three: the controller
supplies the network's part of the input, so nothing needs stating about it. `NotHoldsOfSimulate` is
the falsification corollary: one sampled run violating a specification settles
it, where an enclosure can only ever fail to prove safety.

No `reach_outer_on`: there is no `IsTrajectoryOn` here to hand it a bounded run
from, since a run is already a sequence stepping by `map` from its start
(`TrajectoryLinear`), all covered by `reach_outer`. `ReachUnionOuter` is `Instances`' guarantee.
`SwitchedReachPolyFloatOuter`: every run of the loop an advisory switches.
-/
