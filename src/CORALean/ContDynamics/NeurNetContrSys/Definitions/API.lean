module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ControlNet
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.IsTrajectoryTo
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ReachOptions
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ReachSetExact
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ReachUnionExact
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifyRunFloat
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.Linear
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifySpec
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.SplitRun

/-!
# What `NeurNetContrSys` means

The runs of the loop, `IsTrajectory`, are in the main file, with the plant's input set
`U_nn × U_ext` they are stated with; `IsTrajectoryTo` are those up to any horizon, the last period
cut short. `ReachSetExact`: every state some zero-order-hold run reaches,
quantified over the runs themselves — the exact set, not an enclosure of it. `Linear` is the system
with its external input set, as the family `Reach` is instantiated at, and `ReachUnionExact` what
`Reach` asks of it, at the controller's own `eval`; `ControlNet` is the controller as data, its
layers with their weights; `ReachOptions` is CORA's `options` for
`NeurNetContrSys.reach`.
-/
