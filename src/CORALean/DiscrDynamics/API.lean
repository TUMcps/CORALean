module

public import CORALean.DiscrDynamics.Road.API
public import CORALean.DiscrDynamics.GridPartition.API
public import CORALean.DiscrDynamics.MarkovChain.API

/-!
# Discrete dynamics, collected

CORA's `discrDynamics`: a grid partition of the state space (`GridPartition`) and the Markov
chain of transitions between its cells (`MarkovChain`). The traffic-prediction case study
`ProbOccupancyPrediction`, which builds chains from vehicle models and roads, is not formalized.
-/
