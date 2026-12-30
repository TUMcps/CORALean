module

public import CORALean.NN.Operations.CheckWeightBound
public import CORALean.NN.Operations.CheckClose
public import CORALean.NN.Operations.BufferVisual
public import CORALean.NN.Operations.BufferStore
public import CORALean.NN.Operations.CheckAdamStep
public import CORALean.NN.Operations.CheckSgdStep
public import CORALean.NN.Operations.RaiseOrders
public import CORALean.NN.Operations.SecantLineJacobianFloat
public import CORALean.NN.Operations.SinghLineJacobianFloat
public import CORALean.NN.Operations.LineJacobianDoubledFloat
public import CORALean.NN.Operations.SquareLineJacobianFloat
public import CORALean.NN.Operations.ReluChainEnclose
public import CORALean.NN.Operations.ReluChainGens
public import CORALean.NN.Operations.ReluChainThroughRelu
public import CORALean.NN.Operations.ReluChainOfReluLayers
public import CORALean.NN.Operations.ReluChainSlopeGradient
public import CORALean.NN.Operations.ReluChainSlopeGradientFloat
public import CORALean.NN.Operations.ReluLineAtSlope
public import CORALean.NN.Operations.ReluLineBackprop
public import CORALean.NN.Operations.CrownChainAppend
public import CORALean.NN.Operations.CrownChainBackwardBound
public import CORALean.NN.Operations.CrownChainBackwardRow
public import CORALean.NN.Operations.CrownChainBestBound
public import CORALean.NN.Operations.CrownChainGradient
public import CORALean.NN.Operations.CrownChainLayerBounds
public import CORALean.NN.Operations.CrownChainStartSlopes
public import CORALean.NN.Operations.CrownChainTighten
public import CORALean.NN.Operations.CrownNetActLayer
public import CORALean.NN.Operations.CrownNetAppend
public import CORALean.NN.Operations.CrownNetBackwardRow
public import CORALean.NN.Operations.CrownNetSweepBack
public import CORALean.NN.Operations.CrownRowBoxBound
public import CORALean.NN.Operations.CrownRowThroughProduct
public import CORALean.NN.Operations.CrownRowThroughSoftmax
public import CORALean.NN.Operations.GraphActElementary
public import CORALean.NN.Operations.IntervalChainSensitivityMagnitudes
public import CORALean.NN.Operations.IntervalChainSensitivityMagnitudesFloat
public import CORALean.NN.Operations.IntervalChainSensitivityStack
public import CORALean.NN.Operations.IntervalChainSensitivityStackFloat
public import CORALean.NN.Operations.SetBasedNetSlopeAscent
public import CORALean.NN.Operations.SoftmaxLayerLine
public import CORALean.NN.Operations.SetBasedNetCrownExclusions
public import CORALean.NN.Operations.CrownNetReads
public import CORALean.NN.Operations.SetBasedNetBetterRows
public import CORALean.NN.Operations.ActNetCrownBounding
public import CORALean.NN.Operations.ActNetRecord
public import CORALean.NN.Operations.ActNetLayerNet
public import CORALean.NN.Operations.ActKindRelaxation
public import CORALean.NN.Operations.ActNetEnclosures
public import CORALean.NN.Operations.ActNetEnclose
public import CORALean.NN.Operations.AtSchedule
public import CORALean.NN.Operations.Bucketed
public import CORALean.NN.Operations.BucketTolerance
public import CORALean.NN.Operations.ChainEval
public import CORALean.NN.Operations.CompressionPreprocessing
public import CORALean.NN.Operations.CrownNetEncloseAct
public import CORALean.NN.Operations.CrownNetFreeze
public import CORALean.NN.Operations.FrozenNetReluBab
public import CORALean.NN.Operations.IsConvergent
public import CORALean.NN.Operations.IsDifferentiableChain
public import CORALean.NN.Operations.Enclose
public import CORALean.NN.Operations.EncloseAt
public import CORALean.NN.Operations.Eval
public import CORALean.NN.Operations.ExplainBox
public import CORALean.NN.Operations.ExplanationRefineLoop
public import CORALean.NN.Operations.GreedyAbstractExplanation
public import CORALean.NN.Operations.GreedyMinimalExplanation
public import CORALean.NN.Operations.GrowBucketTolerance
public import CORALean.NN.Operations.InitMergeBuckets
public import CORALean.NN.Operations.IntervalChainBackprop
public import CORALean.NN.Operations.IntervalChainFwd
public import CORALean.NN.Operations.IntervalChainJvp
public import CORALean.NN.Operations.LayerRefinable
public import CORALean.NN.Operations.LayerSensitivity
public import CORALean.NN.Operations.MarginDir
public import CORALean.NN.Operations.MaxOver
public import CORALean.NN.Operations.MergeCols
public import CORALean.NN.Operations.MergeRows
public import CORALean.NN.Operations.MergeRowWeight
public import CORALean.NN.Operations.MinOver
public import CORALean.NN.Operations.NetworkConvergent
public import CORALean.NN.Operations.PropagateBounds
public import CORALean.NN.Operations.Raise
public import CORALean.NN.Operations.Ratio
public import CORALean.NN.Operations.ReducedLinearIdentity
public import CORALean.NN.Operations.ReducedLinearToLayer
public import CORALean.NN.Operations.ReduceOnTheFly
public import CORALean.NN.Operations.ReduceOnTheFlyFrom
public import CORALean.NN.Operations.ReducibleNetworkToNetwork
public import CORALean.NN.Operations.RefinableLayerAtPattern
public import CORALean.NN.Operations.RefinableNetworkEval
public import CORALean.NN.Operations.RefinableNetworkLength
public import CORALean.NN.Operations.Refine
public import CORALean.NN.Operations.RefineLayer
public import CORALean.NN.Operations.RefineLoop
public import CORALean.NN.Operations.EncloseReduceAt
public import CORALean.NN.Operations.RefineVerifyFrom
public import CORALean.NN.Operations.RefineVerify
public import CORALean.NN.Operations.RefinementLipschitz
public import CORALean.NN.Operations.RefinementNeuron
public import CORALean.NN.Operations.RefinementRank
public import CORALean.NN.Operations.RefinementRankAll
public import CORALean.NN.Operations.RefinementRankLayerBias
public import CORALean.NN.Operations.RefineWorst
public import CORALean.NN.Operations.ScheduleCons
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.NN.Operations.GraphNetInDomain
public import CORALean.NN.Operations.Backprop
public import CORALean.NN.Operations.FgsmAttack
public import CORALean.NN.Operations.PgdAttack
public import CORALean.NN.Operations.PgdStep
public import CORALean.NN.Operations.Sensitivity
public import CORALean.NN.Operations.SetBasedNetCrossingSlots
public import CORALean.NN.Operations.ToLayer
public import CORALean.NN.Operations.VerifyReluBab
public import CORALean.NN.Operations.VerifySplit
public import CORALean.NN.Operations.VerifySplitWith
public import CORALean.NN.Operations.SmoothNetworkEval
public import CORALean.NN.Operations.SmoothNetworkNu
public import CORALean.NN.Operations.SmoothNetworkToNonlinearSysDT
public import CORALean.NN.Operations.SmoothNetworkOutputFn
public import CORALean.NN.Operations.WeakDualBound
public import CORALean.NN.Operations.WorstIndex
public import CORALean.NN.Operations.SnakeOrder
public import CORALean.NN.Operations.InputNeuronOrder
public import CORALean.NN.Operations.InputOrderBy
public import CORALean.NN.Operations.WeightLayerEval
public import CORALean.NN.Operations.WeightAccLayer
public import CORALean.NN.Operations.WeightNetworkNormalFormAux
public import CORALean.NN.Operations.WeightNetworkNormalForm
public import CORALean.NN.Operations.RefinableNetworkLayers
public import CORALean.NN.Operations.RefinableNetworkRefinableLayers
public import CORALean.NN.Operations.ActivationKindMergeValues
public import CORALean.NN.Operations.CatTransformer
public import CORALean.NN.Operations.CatReluOn
public import CORALean.NN.Operations.CatMaxSegment
public import CORALean.NN.Operations.CatMaxSegments
public import CORALean.NN.Operations.CatMaxPool
public import CORALean.NN.Operations.IntervalChainFwdFloat
public import CORALean.NN.Operations.IntervalChainBackpropFloat
public import CORALean.NN.Operations.IntervalChainOfReluLayersFloat
public import CORALean.NN.Operations.EncloseUnsafeInputs
public import CORALean.NN.Operations.UnsafeInputConstraints
public import CORALean.NN.Operations.Verify
public import CORALean.NN.Operations.VerifyFloat
public import CORALean.NN.Operations.VerifyHeuristicFloat
public import CORALean.NN.Operations.VerifyOptionsCut
public import CORALean.NN.Operations.VerifyPgdFloat
public import CORALean.NN.Operations.IntervalChainToChain
public import CORALean.NN.Operations.IntervalChainBackpropAtFloat
public import CORALean.NN.Operations.IntervalChainSensitivityFloat
public import CORALean.NN.Operations.HeldChainBackprop
public import CORALean.NN.Operations.HeldChainBackpropFloat
public import CORALean.NN.Operations.SoftmaxLossDer
public import CORALean.NN.Operations.FgsmAttackFloat
public import CORALean.NN.Operations.PgdAttackFloat
public import CORALean.NN.Operations.WeightAccPushLinearFloat
public import CORALean.NN.Operations.WeightAccPushAffineFloat
public import CORALean.NN.Operations.WeightAccLayerFloat
public import CORALean.NN.Operations.WeightNetworkNormalFormAuxFloat
public import CORALean.NN.Operations.WeightNetworkNormalFormFloat
public import CORALean.NN.Operations.InputNeuronOrderFloat
public import CORALean.NN.Operations.CrownBackward
public import CORALean.NN.Operations.CrownBackwardBound
public import CORALean.NN.Operations.GraphNetRun
public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Operations.ReluLayerChainReal
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.NN.Operations.GraphEnvCons
public import CORALean.NN.Operations.GraphNetMaxPool
public import CORALean.NN.Operations.GraphNetMaxPoolFloat
public import CORALean.NN.Operations.GraphNetProductSum
public import CORALean.NN.Operations.GraphNetProductSumFloat
public import CORALean.NN.Operations.CrownBackwardFloat
public import CORALean.NN.Operations.CrownBackwardBoundFloat
public import CORALean.NN.Operations.IntervalChainPropagateBoundsFloat
public import CORALean.NN.Operations.CrownNetAffineBab
public import CORALean.NN.Operations.CrownNetAffineForms
public import CORALean.NN.Operations.CrownNetAlphaBound
public import CORALean.NN.Operations.CrownNetAlphaSlopes
public import CORALean.NN.Operations.CrownNetBestBound
public import CORALean.NN.Operations.CrownNetCrownBab
public import CORALean.NN.Operations.CrownNetEnclose
public import CORALean.NN.Operations.CrownNetNodeBound
public import CORALean.NN.Operations.CrownNetGuidedBound
public import CORALean.NN.Operations.CrownNetLayerBounds
public import CORALean.NN.Operations.CrownNetRootNode
public import CORALean.NN.Operations.CrownNetStartSlopes
public import CORALean.NN.Operations.CrownNetSweep
public import CORALean.NN.Operations.CrownNetTighten
public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Operations.GraphSlotsErrors
public import CORALean.NN.Operations.GraphSlotsPick
public import CORALean.NN.Operations.GraphSlotsCarry
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerEnclosures
public import CORALean.NN.Operations.ReluLayerHeldChain
public import CORALean.NN.Operations.ReluLayerHeldRecord
public import CORALean.NN.Operations.ReluLayerHold
public import CORALean.NN.Operations.ReluLayerSideRow
public import CORALean.NN.Operations.ReluLayerInputGenerators
public import CORALean.NN.Operations.ReluLayerListedSplits
public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.NN.Operations.ReluLayerReluRows
public import CORALean.NN.Operations.ReluLayerSlopeGradient
public import CORALean.NN.Operations.ReluLayerSlotWeights
public import CORALean.NN.Operations.ReluGraphLayers
public import CORALean.NN.Operations.ReluGraphNetwork
public import CORALean.NN.Operations.SetBasedNetAdamSlopes
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.SetBasedNetCheckPoints
public import CORALean.NN.Operations.SetBasedNetCrownBounding
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.SetBasedNetScoreSplits
public import CORALean.NN.Operations.SetBasedNetZonotopeBounding
public import CORALean.NN.Operations.VerifyCrownBab
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.NN.Operations.ReluLayerSidesEmpty
public import CORALean.NN.Operations.SetBasedNetDropEmpty
public import CORALean.NN.Operations.GraphNetRootSafe
public import CORALean.NN.Operations.NamedNetNetwork
public import CORALean.NN.Operations.NamedNetEvaluateBox
public import CORALean.NN.Operations.NamedNetViolatesAt
public import CORALean.NN.Operations.NamedNetCombineVerdicts
public import CORALean.NN.Operations.NamedActReal
public import CORALean.NN.Operations.GatherSlots
public import CORALean.NN.Operations.CrownNetWindow
public import CORALean.NN.Operations.CrownNetWindowBounds
public import CORALean.NN.Operations.SetBasedNetOuterBox
public import CORALean.NN.Operations.SetBasedNetCaseChunks
public import CORALean.NN.Operations.SetBasedNetChunksVerdict
public import CORALean.NN.Operations.SetBasedNetInnerBox
public import CORALean.NN.Operations.SetBasedNetOuterCenter
public import CORALean.NN.Operations.CrownNetSameForm
public import CORALean.NN.Operations.SetBasedNetConfirm
public import CORALean.NN.Operations.SetBasedNetCloseEmpty
public import CORALean.NN.Operations.VnnLibParse

/-!
# What a network does, collected

`Enclose` is the pipeline; `ToLayer` nests a sub-network as a layer; `VerifySplit(With)` recurses
`Enclose` over a spec's check (a checker); `ChainEval` is an exact chain's composite. `ExplainBox`
is the set an explanation query asks over, `GreedyMinimalExplanation`
and `GreedyAbstractExplanation` (`ExplanationRefineLoop`) the searches for one.
`LayerSensitivity` and `Sensitivity` backpropagate the Jacobian a refinement heuristic weights a
neuron's error by; `IsDifferentiableChain` is when `SensitivityFDeriv` makes it the derivative.

A schedule, the refinement loop's state, is taken apart by `ScheduleHead`/`ScheduleTail` and
built by `ScheduleCons`, `Raise`/`Refine`/`RefineLayer`/`RefineLoop`; `AtSchedule`/`EncloseAt`
read one against a network through `RefinableLayerAtPattern`, `LayerRefinable` a layer with
nothing to spend, `RefinableNetworkEval`/`Length` the network's map and length.
`RefinementRank*`/`WorstIndex`/`RefineWorst`/`RefinementNeuron` pick where a step goes;
`IsConvergent`/`NetworkConvergent`/`RefinementLipschitz` are the convergence hypotheses.

Network reduction, written once over the scalar: `BucketTolerance` is [1, Alg. 1], out of
`MaxOver`, `MinOver`, `Ratio`, the merge-bucket builders and its two loops; `ReduceOnTheFly` is
[1, Alg. 2], `ReduceOnTheFlyFrom` its loop and `MergeRows`/`MergeCols` [1, Prop. 4];
`CompressionPreprocessing` is [1, Alg. 3], `ReducedLinearIdentity` its kernel.
`ReducedLinearToLayer`/`ReducibleNetworkToNetwork` lay a reducible network out as layers;
`MergeRowWeight`/`Bucketed` are a merge's cost factor and count.
`CatTransformer` is [2, Fig. 8]; `CatReluOn`, `CatMaxPool` (`CatMaxSegment(s)`) AI2's CAT forms.

## References

* [1] [T. Ladner and M. Althoff. "Fully Automatic Neural Network Reduction for Formal Verification".
      Transactions on Machine Learning Research,
      2025.](../../../../references/2023/ladner-tmlr-network-reduction.md)
* [2] [T. Gehr, M. Mirman, D. Drachsler-Cohen, P. Tsankov, S. Chaudhuri and M. Vechev. "AI2: Safety
      and Robustness Certification of Neural Networks with Abstract Interpretation". 2018 IEEE
      Symposium on Security and Privacy (SP), 2018.](../../../../references/2018/gehr-sp-ai2.md)
-/
