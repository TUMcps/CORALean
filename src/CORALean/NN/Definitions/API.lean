module

public import CORALean.NN.Definitions.AffineReluNet
public import CORALean.NN.Definitions.ReluChain
public import CORALean.NN.Definitions.ReluChainIsSmoothAlong
public import CORALean.NN.Definitions.ReluLine
public import CORALean.NN.Definitions.ReluLineIsSmoothAlong
public import CORALean.NN.Definitions.CrownChain
public import CORALean.NN.Definitions.CrownChainTraces
public import CORALean.NN.Definitions.CrownPass
public import CORALean.NN.Definitions.CrownRowLeast
public import CORALean.NN.Definitions.GraphElementary
public import CORALean.NN.Definitions.ActNet
public import CORALean.NN.Definitions.Chain
public import CORALean.NN.Definitions.FactorNeuron
public import CORALean.NN.Definitions.FrozenNet
public import CORALean.NN.Definitions.IntervalChain
public import CORALean.NN.Definitions.IsInMergeBucket
public import CORALean.NN.Definitions.MinSuffExplanation
public import CORALean.NN.Definitions.MinSuffExplanationAbstract
public import CORALean.NN.Definitions.MinSuffExplanationExact
public import CORALean.NN.Definitions.Misclassified
public import CORALean.NN.Definitions.ReducibleNetwork
public import CORALean.NN.Definitions.Reduction
public import CORALean.NN.Definitions.RefinableLayer
public import CORALean.NN.Definitions.RefinableNetwork
public import CORALean.NN.Definitions.RefinableNetworkImage
public import CORALean.NN.Definitions.ReluBab
public import CORALean.NN.Definitions.ReluBabOptions
public import CORALean.NN.Definitions.Sandwich
public import CORALean.NN.Definitions.Schedule
public import CORALean.NN.Definitions.SmoothNetwork
public import CORALean.NN.Definitions.Encloses
public import CORALean.NN.Definitions.SuffExplanation
public import CORALean.NN.Definitions.SuffExplanationAbstract
public import CORALean.NN.Definitions.SuffExplanationExact
public import CORALean.NN.Definitions.WeightAcc
public import CORALean.NN.Definitions.WeightLayer
public import CORALean.NN.Definitions.WeightNetwork
public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Definitions.ActivationKind
public import CORALean.NN.Definitions.AffineBab
public import CORALean.NN.Definitions.Bracket
public import CORALean.NN.Definitions.Cat
public import CORALean.NN.Definitions.CatDomain
public import CORALean.NN.Definitions.CrownBab
public import CORALean.NN.Definitions.CrownBabGuide
public import CORALean.NN.Definitions.SetBasedLoss
public import CORALean.NN.Definitions.IntervalChainFloat
public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Definitions.ReluLayerHoldsSide
public import CORALean.NN.Definitions.ReluGraph
public import CORALean.NN.Definitions.IntervalChainFloatEncloses
public import CORALean.NN.Definitions.HeldChain
public import CORALean.NN.Definitions.HeldChainFloat
public import CORALean.NN.Definitions.HeldChainFloatEncloses
public import CORALean.NN.Definitions.IsRelaxationOf
public import CORALean.NN.Definitions.VerifyResult
public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.NN.Definitions.VerifyRunFloat
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharing
public import CORALean.NN.Definitions.SetBasedNetEnclosesSharingRows
public import CORALean.NN.Definitions.PgdOptionsFloat
public import CORALean.NN.Definitions.PgdRowFloat
public import CORALean.NN.Definitions.PgdRunFloat
public import CORALean.NN.Definitions.WeightLayerFloat
public import CORALean.NN.Definitions.WeightAccFloat
public import CORALean.NN.Definitions.WeightNetworkFloat
public import CORALean.NN.Definitions.WeightLayerEnclosesFloat
public import CORALean.NN.Definitions.WeightAccEnclosesFloat
public import CORALean.NN.Definitions.WeightNetworkEnclosesFloat
public import CORALean.NN.Definitions.CrownNet
public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Definitions.GraphEnv
public import CORALean.NN.Definitions.GraphNet
public import CORALean.NN.Definitions.GraphNetFloat
public import CORALean.NN.Definitions.CrownNetLayerInputs
public import CORALean.NN.Definitions.CrownNetTraces
public import CORALean.NN.Definitions.CrownNetMeets
public import CORALean.NN.Definitions.GraphSlots
public import CORALean.NN.Definitions.SetBasedNetAdamOptions
public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Definitions.SetBasedNetEnclosures
public import CORALean.NN.Definitions.SetBasedNetSlopeOptions
public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.NN.Definitions.NamedNetFloat
public import CORALean.NN.Definitions.SetBasedNetHoldsOnBoxes
public import CORALean.NN.Definitions.SetBasedNetRound32
public import CORALean.NN.Definitions.VnnLib
public import CORALean.NN.Definitions.VnnLibCase
public import CORALean.NN.Definitions.VnnLibProperty

/-!
# What a network means, collected

The types a network is assembled from and the propositions its guarantees are stated in, never
run: `Chain`, one exact function per layer; `RefinableLayer`, `RefinableNetwork` and its exact
`RefinableNetworkImage`, with `Schedule`, the refinement loop's state; `MergeBucket`, the
neuron-merging buckets; `ReducibleNetwork`, the form the reduction algorithms read and
write, with the instances `Φ` stands for; and `Reduction`'s `ReducesAt`, reducing many layers
soundly.
`Cat` and `CatDomain` are AI2's conditional affine form of a network and what an abstract
domain owes it.
-/
