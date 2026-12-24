module

public import CORALean.ContDynamics.Reach.Operations.Check
public import CORALean.ContDynamics.Reach.Operations.HorizonStep
public import CORALean.ContDynamics.Reach.Operations.StepCount
public import CORALean.ContDynamics.Reach.Operations.Horizon
public import CORALean.ContDynamics.Reach.Operations.Periods
public import CORALean.ContDynamics.Reach.Operations.Steps

/-!
# What every `Reach` instance computes

`Check`: a specification checked on what `reach` returns, `false` where it
returned `none`. `Steps`: the step count `(tFinal - tStart) / Δt`, kept
only if it is exactly a natural number; `Horizon`: the end of the whole steps
that cover any `tFinal`. `Periods`: the step sizes of every control period of a
sampled loop, taken only if they sum to the period and to the horizon.
-/
