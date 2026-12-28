# nn/@neuralNetwork

CORA methods of `nn/@neuralNetwork/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NN/`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `addVisualizationLayers` | out-of-scope | n/a — plotting/display |  |
| `backprop` | float | [`Chain.backprop`](../../../src/CORALean/NN/Operations/Backprop.lean), [`Chain.backprop_eq_transpose_mulVec`](../../../src/CORALean/NN/Theorems/BackpropEqTranspose.lean), [`Chain.backprop_eq_fderiv_transpose`](../../../src/CORALean/NN/Theorems/BackpropEqFDerivTranspose.lean) · float: [`IntervalChain.backpropAt`](../../../src/CORALean/NN/Operations/IntervalChainBackpropAtFloat.lean), [`IntervalChain.backpropAt_outer`](../../../src/CORALean/NN/Theorems/IntervalChainBackpropAtFloatOuter.lean), [`Real.IntervalChain.backprop_degenerate`](../../../src/CORALean/NN/Theorems/IntervalChainBackpropDegenerate.lean), [`Real.IntervalChain.toChain`](../../../src/CORALean/NN/Operations/IntervalChainToChain.lean) | route a — point gradient only: backprop is the transposed Jacobian `(sensitivity x)ᵀ g`, and `(D eval x)ᵀ g` where every layer is differentiable; the interval and zonotope batch variants stay `—`. Details below. |
| `backpropIntervalBatch` | float | [`IntervalChain.backprop`](../../../src/CORALean/NN/Operations/IntervalChainBackprop.lean), [`IntervalChain.backprop_adjoint`](../../../src/CORALean/NN/Theorems/IntervalChainBackpropAdjoint.lean), [`IntervalChain.fwd_hasDerivAt`](../../../src/CORALean/NN/Theorems/IntervalChainFwdHasDerivAt.lean), [`IntervalChain.fwd`](../../../src/CORALean/NN/Operations/IntervalChainFwd.lean) · float: [`IntervalChain.backprop`](../../../src/CORALean/NN/Operations/IntervalChainBackpropFloat.lean), [`IntervalChain.backprop_outer`](../../../src/CORALean/NN/Theorems/IntervalChainBackpropFloatOuter.lean), [`IntervalChain.fwd`](../../../src/CORALean/NN/Operations/IntervalChainFwdFloat.lean), [`IntervalChain.fwd_outer`](../../../src/CORALean/NN/Theorems/IntervalChainFwdFloatOuter.lean), [`IntervalChain`](../../../src/CORALean/NN/Definitions/IntervalChainFloat.lean), [`IntervalChain.Encloses`](../../../src/CORALean/NN/Definitions/IntervalChainFloatEncloses.lean), [`EnclosesScalar`](../../../src/CORALean/NN/Definitions/Basic.lean) | route a — float: one interval, chains of linear and activation layers only (the interval rule of the linear layer, `gl ← σ'(l) ⊙ gl` of an increasing activation), no weight update (`updateWeights` stores gradients in the layer and returns nothing): the returned gradient is the adjoint of the tangent propagation, which is the derivative of the interval forward pass along any curve of intervals. The other layers' `backpropIntervalBatch` are not given. Details below. |
| `backpropZonotopeBatch` | out-of-scope | n/a — matlab-runtime | validating wrapper of `backpropZonotopeBatch_` |
| `backpropZonotopeBatch_` | out-of-scope | n/a — solver-dependent | a training step: loops the layers' `backpropZonotopeBatch` backwards, which step stored slope variables by `verif_slope_optim_step_size`, rank approximation-error generators by `approx_error_order` and update weights; the result is a gradient-descent update of a training loop (as `train`), not a set operation, and no guarantee about a set is stated |
| `calcSensitivity` | float | [`Chain.sensitivity`](../../../src/CORALean/NN/Operations/Sensitivity.lean), [`Chain.sensitivity_eq_fderiv`](../../../src/CORALean/NN/Theorems/SensitivityFDeriv.lean), [`Layer.sensitivity_eq_of_hasFDerivAt`](../../../src/CORALean/NN/Theorems/SensitivityOfMatrix.lean) · float: [`IntervalChain.sensitivity`](../../../src/CORALean/NN/Operations/IntervalChainSensitivityFloat.lean), [`IntervalChain.sensitivity_outer`](../../../src/CORALean/NN/Theorems/IntervalChainSensitivityFloatOuter.lean), [`Real.IntervalChain.toChain`](../../../src/CORALean/NN/Operations/IntervalChainToChain.lean) | route a — float: `IntervalChain.sensitivity` is CORA's recursion at float, a forward pass placing each layer's input in a box and the layers' Jacobians multiplied back from the output, `S ← S · Jᵢ`, each product an outward-rounded `Interval.matMul` (a linear layer's Jacobian the point matrix of its weights, an activation's the diagonal of its stored derivative enclosure over the box it received). `sensitivity_outer`: for a float chain standing for a smooth real one (`IntervalChain.Encloses`, `IsSmooth`) the real `Chain.sensitivity` of the chain of its layers (`Real.IntervalChain.toChain`) at every point of the input box lies in the Jacobian box. Only the layer kinds of `IntervalChain`, linear and entrywise activation |
| `castWeights` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `clearVisualizationLayerPlots` | out-of-scope | n/a — plotting/display |  |
| `computeFGSMAttack` | float | [`Chain.fgsmAttack`](../../../src/CORALean/NN/Operations/FgsmAttack.lean), [`Chain.fgsmAttack_dist_le`](../../../src/CORALean/NN/Theorems/FgsmAttackDistLe.lean) · float: [`IntervalChain.fgsmAttack`](../../../src/CORALean/NN/Operations/FgsmAttackFloat.lean), [`IntervalChain.fgsmAttack_outer`](../../../src/CORALean/NN/Theorems/FgsmAttackFloatOuter.lean) | route a — `x + ε .* sign(grad)` with `grad` the `Chain.backprop` of the loss derivative (an argument, as CORA's `lossDer`); `‖z - x‖∞ ≤ ε` for `ε ≥ 0`. Only the numeric attack, every layer (`idxLayer` default). Float: `IntervalChain.fgsmAttack` runs the same three steps in boxes, `y` the forward box, `grad` the box of `IntervalChain.backpropAt`, `z = x + ε .* sign(grad)` with `Interval.sign` of the gradient box (`[-1, 1]` where it contains `0`); the loss derivative is a float enclosure of CORA's `lossDer` handed in as it is. `fgsmAttack_outer`: for a float chain standing for a smooth real one (`IntervalChain.Encloses`, `IsSmooth`) and an enclosing `lossDerF`, the real `fgsmAttack` of the chain of its layers lies in the box; the box inputs (`X`, the step box) let the result feed the next pass of `computePGDAttack` |
| `computePGDAttack` | float | [`Chain.pgdAttack`](../../../src/CORALean/NN/Operations/PgdAttack.lean), [`Chain.pgdStep`](../../../src/CORALean/NN/Operations/PgdStep.lean), [`Chain.pgdAttack_mem_box`](../../../src/CORALean/NN/Theorems/PgdAttackMemBox.lean) · float: [`IntervalChain.pgdAttack`](../../../src/CORALean/NN/Operations/PgdAttackFloat.lean), [`IntervalChain.pgdAttack_outer`](../../../src/CORALean/NN/Theorems/PgdAttackFloatOuter.lean), [`SetBasedNet.verifyPgd`](../../../src/CORALean/NN/Operations/VerifyPgdFloat.lean), [`SetBasedNet.verifyPgd_sound`](../../../src/CORALean/NN/Theorems/VerifyPgdFloatSound.lean) | route a — deterministic (no `rand` in the body): `Q` passes of an FGSM step then a clip to `[max(l, x - ε), min(u, x + ε)]`, the step size decaying at the listed iterations; the result lies in `[l, u]` and within `ε` of `x`, when that box is nonempty and `Q ≥ 1`. CORA's default `l = -∞`, `u = +∞` is the caller's. Float: `IntervalChain.pgdAttack` runs the `Q` passes on boxes, one `IntervalChain.fgsmAttack` per pass at the box the last left, the step size a scalar box multiplied by the decay at the listed iterations, the bounds `max(l, x - ε)` and `min(u, x + ε)` rounded outward and the clip `min(u, max(l, z))` monotone, lower bound with lower bound. `pgdAttack_outer`: the real `pgdAttack` of the chain of the layers (`IntervalChain.Encloses`, `IsSmooth`, enclosing `lossDerF`) lies in the final box. `verifyPgd`: CORA.cpp's attacks of verify. Details below. |
| `computeReducedNetwork` | float | [`reduceOnTheFly`](../../../src/CORALean/NN/Operations/ReduceOnTheFly.lean), [`reduceOnTheFlyFrom`](../../../src/CORALean/NN/Operations/ReduceOnTheFlyFrom.lean), [`neuronMerging_network_outer`](../../../src/CORALean/NN/Theorems/NeuronMergingNetworkOuter.lean), [`neuronMerging_sandwich_outer`](../../../src/CORALean/NN/Theorems/NeuronMergingOuter.lean), [`reduceOnTheFly_outer`](../../../src/CORALean/NN/Theorems/ReduceOnTheFlyOuter.lean) | route b — `reduceOnTheFly` and its soundness are stated for any `FloatOps 𝕋`, computable |
| `convertDLToolboxNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `convertToDLToolboxNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `copyNeuralNetwork` | out-of-scope | n/a — matlab-runtime |  |
| `display` | out-of-scope | n/a — plotting/display |  |
| `enumerateLayers` | out-of-scope | n/a — matlab-runtime | bookkeeping: flattens the nested `nnCompositeLayer` objects into cell arrays of layer handles with ancestor, predecessor and successor index vectors; a `NeuralNetwork` is a chain with no composite layer (a branch is a wider chain), so the enumeration is the identity and has no set semantics |
| `evaluate` | float | [`Chain.eval`](../../../src/CORALean/NN/Operations/ChainEval.lean), [`NeuralNetwork.eval`](../../../src/CORALean/NN/Operations/Eval.lean), [`RefinableNetwork.eval`](../../../src/CORALean/NN/Operations/RefinableNetworkEval.lean), [`NeuralNetwork.encloses_eval`](../../../src/CORALean/NN/Theorems/EnclosesEval.lean), [`NeuralNetwork.enclose`](../../../src/CORALean/NN/Operations/Enclose.lean), [`NeuralNetwork.enclose_outer`](../../../src/CORALean/NN/Theorems/Basic.lean) | route b — numeric evaluation is the enclosure of a point set: `NeuralNetwork.enclose` is stated for any set representation, no scalar named, and `enclose_outer` says the image of `eval` lies in it; the float layers instantiate it (`Examples/RunnableFloat.lean`). `Chain.eval` itself stays the real function, the specification |
| `evaluateZonotopeBatch` | float | [`NeuralNetwork.enclose`](../../../src/CORALean/NN/Operations/Enclose.lean), [`NeuralNetwork.Encloses.enclose_outer`](../../../src/CORALean/NN/Theorems/EncloseOuter.lean), [`NeuralNetwork.enclose_outer`](../../../src/CORALean/NN/Theorems/Basic.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `evaluateZonotopeBatch_` | float | [`NeuralNetwork.enclose`](../../../src/CORALean/NN/Operations/Enclose.lean), [`NeuralNetwork.Encloses.enclose_outer`](../../../src/CORALean/NN/Theorems/EncloseOuter.lean), [`NeuralNetwork.enclose_outer`](../../../src/CORALean/NN/Theorems/Basic.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `evaluate_` | float | [`NeuralNetwork.enclose`](../../../src/CORALean/NN/Operations/Enclose.lean), [`NeuralNetwork.Encloses.enclose_outer`](../../../src/CORALean/NN/Theorems/EncloseOuter.lean), [`NeuralNetwork.enclose_outer`](../../../src/CORALean/NN/Theorems/Basic.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `explain` | float | [`explanationRefineLoop`](../../../src/CORALean/NN/Operations/ExplanationRefineLoop.lean), [`greedyAbstractExplanation`](../../../src/CORALean/NN/Operations/GreedyAbstractExplanation.lean), [`explanationRefineLoop_iff`](../../../src/CORALean/NN/Theorems/ExplanationRefineLoopIff.lean), [`greedyAbstractExplanation_eq_greedyMinimalExplanation`](../../../src/CORALean/NN/Theorems/GreedyAbstractExplanationEqGreedyMinimalExplanation.lean), [`minSuffExplanation_iff_counterexample`](../../../src/CORALean/NN/Counterexamples/MinSuffExplanation.lean), [`suffExplanation_of_exact`](../../../src/CORALean/NN/Theorems/SuffExplanationOfExact.lean) | route b (scalar-free) — the abstraction-refinement loops (`explanationRefineLoop`, `greedyAbstractExplanation`, `greedyMinimalExplanation`) are Boolean recursions over caller-supplied sufficiency oracles on feature sets, computing no number; the theorems say the loop decides the exact sufficiency query given sound oracles, whichever scalar the oracle runs in |
| `exportAsJSON` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `exportAsStruct` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `exportNetworkAsCellArray` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `exportONNXNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `generateFromString` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `generateRandom` | out-of-scope | n/a — random/sampling |  |
| `getFromCellArray` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `getInputNeuronOrder` | float | [`getInputNeuronOrder`](../../../src/CORALean/NN/Operations/InputNeuronOrder.lean), [`InputOrderMethod`](../../../src/CORALean/NN/Definitions/Basic.lean), [`snakeOrder`](../../../src/CORALean/NN/Operations/SnakeOrder.lean), [`getInputNeuronOrder_perm`](../../../src/CORALean/NN/Theorems/InputNeuronOrderPerm.lean), [`snakeOrder_coe`](../../../src/CORALean/NN/Theorems/SnakeOrderMultiset.lean) · float: [`IntervalChain.getInputNeuronOrder`](../../../src/CORALean/NN/Operations/InputNeuronOrderFloat.lean), [`IntervalChain.getInputNeuronOrder_eq`](../../../src/CORALean/NN/Theorems/InputNeuronOrderFloatEq.lean), [`IntervalChain.sensitivity`](../../../src/CORALean/NN/Operations/IntervalChainSensitivityFloat.lean) | route a — the three methods `in-order`, `snake`, `sensitivity`, with 0-based indices; the claim is that the result is a permutation of the ranked neurons (`n`, or `h * w` given `inputSize`) for every method, `snake` through the spiral visiting each cell once, `sensitivity` through a stable sort of the channel-averaged mean absolute sensitivity ([`Chain.sensitivity`](../../../src/CORALean/NN/Operations/Sensitivity.lean)). That the sort is ascending, so that the least sensitive neuron comes first, is not a theorem; `snake` without `inputSize` is empty where CORA errors. Details below. |
| `getNormalForm` | float | [`WeightNetwork.normalForm`](../../../src/CORALean/NN/Operations/WeightNetworkNormalForm.lean), [`WeightNetwork.normalFormAux`](../../../src/CORALean/NN/Operations/WeightNetworkNormalFormAux.lean), [`WeightNetwork.normalForm_eval`](../../../src/CORALean/NN/Theorems/WeightNetworkNormalFormEval.lean) · float: [`WeightNetwork.normalForm`](../../../src/CORALean/NN/Operations/WeightNetworkNormalFormFloat.lean), [`WeightNetwork.normalFormAux`](../../../src/CORALean/NN/Operations/WeightNetworkNormalFormAuxFloat.lean), [`WeightNetwork.normalForm_encloses`](../../../src/CORALean/NN/Theorems/WeightNetworkNormalFormFloatEncloses.lean), [`WeightNetwork.normalFormAux_encloses`](../../../src/CORALean/NN/Theorems/WeightNetworkNormalFormAuxFloatEncloses.lean) | route a — exact (`=`): the fused network computes the same function, over any semiring, so at ℝ the weights are the exact products `W₂ W₁`, `W₂ b₁ + b₂`. Covers linear, elementwise affine and identity layers around opaque pointwise activations; convolutions (converted to linear first in CORA) and reshape layers are not covered, nor the early return for a network already in normal form (same function). Details below. |
| `getNumMessagePassingSteps` | out-of-scope | n/a — matlab-runtime | a pure count of the network's layers, neurons or parameters (bookkeeping, no set semantics) |
| `getNumNeurons` | out-of-scope | n/a — matlab-runtime | a pure count of the network's layers, neurons or parameters (bookkeeping, no set semantics) |
| `getNumParams` | out-of-scope | n/a — matlab-runtime | a pure count of the network's layers, neurons or parameters (bookkeeping, no set semantics) |
| `getOrderPattern` | out-of-scope | n/a — matlab-runtime | field getter |
| `getRefinableLayers` | float | [`RefinableNetwork.refinableLayers`](../../../src/CORALean/NN/Operations/RefinableNetworkRefinableLayers.lean), [`RefinableNetwork.layers`](../../../src/CORALean/NN/Operations/RefinableNetworkLayers.lean), [`RefinableNetwork.mem_refinableLayers_iff`](../../../src/CORALean/NN/Theorems/RefinableNetworkMemRefinableLayers.lean) | route b (scalar-free) — the filter of the layers by CORA's `is_refinable` flag, which is the supplied predicate here (a constant of the layer class in CORA); a layer is listed iff it is a layer of the network and flagged, order kept. [`Schedule.refineLayer`](../../../src/CORALean/NN/Operations/RefineLayer.lean) is the refinement step (row `refine`), not this listing |
| `importFromJSON` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `importFromStruct` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `initWeights` | out-of-scope | n/a — random/sampling |  |
| `neuralNetwork` | float | [`NeuralNetwork.encloses_eval`](../../../src/CORALean/NN/Theorems/EnclosesEval.lean), [`Enclose.toLayer_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`NeuralNetwork.toLayer_encloses`](../../../src/CORALean/NN/Theorems/ToLayerEncloses.lean), [`NeuralNetwork.ofLayer_encloses`](../../../src/CORALean/NN/Theorems/Basic.lean), [`NeuralNetwork`](../../../src/CORALean/NN/NeuralNetwork.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `nonlinearSysDT` | proved | [`SmoothNetwork.toNonlinearSysDT`](../../../src/CORALean/NN/Operations/SmoothNetworkToNonlinearSysDT.lean), [`SmoothNetwork.outputFn`](../../../src/CORALean/NN/Operations/SmoothNetworkOutputFn.lean), [`SmoothNetwork.outputFn_zero`](../../../src/CORALean/NN/Theorems/SmoothNetworkOutputFnZero.lean), [`SmoothNetwork.elementwiseAffine_cora_counterexample`](../../../src/CORALean/NN/Counterexamples/SmoothNetworkCora.lean) | cora-issue — CORA's `@neuralNetwork/nonlinearSysDT.m` builds `f(x,u)` and states `func(x,0)` is equal to `evaluate(net, x)`, but its elementwise-affine branch is `(f) + offset`, dropping the layer's `scale` (its own `evaluateNumeric` is `scale .* input + offset`), so the claim fails for any `scale ≠ 1` (read from the source, not run). Formalized with the scale kept, so `f(x,0) = evaluate(net,x)` holds; a counterexample theorem shows the printed branch differs; here the scale is kept and `f(x,0) = evaluate(net,x)` is proved. The update is the identity and `f` the output function `g` of the system, `u` stacks one bias perturbation per linear layer; the supported layers are linear, elementwise affine, tanh, ReLU and sigmoid, read from `SmoothNetwork` since `NeuralNetwork` holds its layer kinds opaquely; real scalar only |
| `prepareForZonoBatchEval` | out-of-scope | n/a — matlab-runtime | bookkeeping: assigns generator ids, neuron ids and approximation-error generator slots by mutating the layer handle objects (`genIds`, `neuronIds`, `approxErrGenIds`, `maxGens`) so the batched training evaluation allocates nothing; no set semantics of its own, `Layer.generatorReduction` takes its `maxGens` as data |
| `propagateBounds` | float | [`NeuralNetwork.Encloses.propagateBounds_outer`](../../../src/CORALean/NN/Theorems/PropagateBoundsOuter.lean), [`NeuralNetwork.propagateBounds`](../../../src/CORALean/NN/Operations/PropagateBounds.lean) · float interval chain: [`IntervalChain.propagateBounds`](../../../src/CORALean/NN/Operations/IntervalChainPropagateBoundsFloat.lean), [`IntervalChain.propagateBounds_outer`](../../../src/CORALean/NN/Theorems/IntervalChainPropagateBoundsFloatOuter.lean) | route b — stated for any set representation with `Intersection`, no scalar named; the float interval layers instantiate it (`RunnableFloat.propagateBoundsRun`). Outer: the bounds the next activation layer stores are the interval image through the stretch of layers from layer `i`, met with the bounds it held; sound at any `f` the stretch is sound at, given that the held bounds contain the image of the input bounds (which is what makes them bounds of that input). The stretch is the argument (finding the next activation layer and the `propagate_bounds`/`reuse_bounds` gates are the caller's), and the store into `layer_j.l`, `layer_j.u` is the returned set |
| `readGNNdata` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readGNNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readGNNnetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readJSONNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readNNetNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readONNXNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readSherlockNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `readYMLNetwork` | out-of-scope | n/a — io/conversion-to-matlab-objects |  |
| `reduceGNNForNode` | float | [`GNN.reduceGNNForNode_exact`](../../../src/CORALean/NN/Graph/Theorems/ReduceGNNForNodeExact.lean), [`GNN.reduceGNNForNode`](../../../src/CORALean/NN/Graph/Operations/ReduceGNNForNode.lean), [`GNN.reducedSteps`](../../../src/CORALean/NN/Graph/Operations/ReducedSteps.lean), [`GNN.reducedSteps_row`](../../../src/CORALean/NN/Graph/Theorems/ReducedStepsRow.lean), [`GNN.reduceKeep`](../../../src/CORALean/NN/Graph/Operations/ReduceKeep.lean), [`GNN.ball_subset_reduceKeep`](../../../src/CORALean/NN/Graph/Theorems/BallSubsetReduceKeep.lean), [`GNN.reduceKeep_zero_steps_ne_singleton`](../../../src/CORALean/NN/Graph/Counterexamples/ReduceKeepZeroStepsCora.lean) · float: [`GNN.reduceGNNForNodeFloat`](../../../src/CORALean/NN/Graph/Operations/ReduceGNNForNodeFloat.lean), [`GNN.reduceGNNForNodeFloat_outer`](../../../src/CORALean/NN/Graph/Theorems/ReduceGNNForNodeFloatOuter.lean), [`GNN.reducedStepsFloat`](../../../src/CORALean/NN/Graph/Operations/ReducedStepsFloat.lean), [`GNN.reducedStepsFloat_outer`](../../../src/CORALean/NN/Graph/Theorems/ReducedStepsFloatOuter.lean), [`GNN.reduceKeepFloat`](../../../src/CORALean/NN/Graph/Operations/ReduceKeepFloat.lean), [`GNN.ballFloat`](../../../src/CORALean/NN/Graph/Operations/BallFloat.lean), [`GNN.support`](../../../src/CORALean/NN/Graph/Operations/SupportFloat.lean) | cora-issue — CORA's `@neuralNetwork/reduceGNNForNode.m` documents that it removes all nodes not relevant to the output at node `n0`, and marks its no-message-passing case `% no gnn, return`, but sets `gnn_red = obj` without a `return`. With `numMPsteps == 0` it goes on and builds a network whose first projection keeps the nodes within distance `numMPsteps + 1 = 1` of `n0`, and no later projection (there is no `nnGCNLayer`) narrows that to `n0`. On the graph with one edge the kept set of node `0` contains node `1` (read from the source, not run). Formalized with CORA's keep sets (`GNN.reduceKeep`), for which the reduced network answers for the node exactly at every `L` (`GNN.reduceGNNForNode_exact`), and a counterexample theorem shows the kept set at `L = 0` is not `{v}`. Details below. |
| `refine` | float | [`Schedule.refine`](../../../src/CORALean/NN/Operations/Refine.lean), [`Schedule.refineLoop`](../../../src/CORALean/NN/Operations/RefineLoop.lean), [`RefinableNetwork.image_subset_refine`](../../../src/CORALean/NN/Theorems/ImageSubsetRefine.lean), [`RefinableNetwork.image_subset_refineLoop`](../../../src/CORALean/NN/Theorems/ImageSubsetRefineLoop.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `reset` | out-of-scope | n/a — matlab-runtime |  |
| `resetApproxOrder` | out-of-scope | n/a — matlab-runtime |  |
| `resetBounds` | out-of-scope | n/a — matlab-runtime |  |
| `resetGNN` | out-of-scope | n/a — matlab-runtime |  |
| `setInputSize` | out-of-scope | n/a — matlab-runtime |  |
| `train` | out-of-scope | n/a — solver-dependent | result determined by a training loop |
| `verify` | proved | [`NeuralNetwork.verifySplit`](../../../src/CORALean/NN/Operations/VerifySplit.lean), [`NeuralNetwork.verifySplit_sound`](../../../src/CORALean/NN/Theorems/VerifySplitSound.lean), [`SetBasedNet.verify`](../../../src/CORALean/NN/Operations/Verify.lean), [`SetBasedNet.verify`](../../../src/CORALean/NN/Operations/VerifyFloat.lean), [`SetBasedNet.computeHeuristic`](../../../src/CORALean/NN/Operations/VerifyHeuristicFloat.lean), [`SetBasedNet.verify_sound`](../../../src/CORALean/NN/Theorems/IsVerifySound.lean), [`SetBasedNet.encloseUnsafeInputs`](../../../src/CORALean/NN/Operations/EncloseUnsafeInputs.lean), [`SetBasedNet.encloseUnsafeInputs_outer`](../../../src/CORALean/NN/Theorems/EncloseUnsafeInputsOuter.lean), [`Zonotope.zonotackFactors`](../../../src/CORALean/ContSet/Zonotope/Real/Operations/ZonotackFactors.lean), [`Zonotope.zonotackFactors_isLeast`](../../../src/CORALean/ContSet/Zonotope/Real/Theorems/ZonotackFactorsIsLeast.lean), [`Zonotope.inter_ineqs_eq_empty_of_row`](../../../src/CORALean/ContSet/Zonotope/Real/Theorems/InterIneqsEqEmptyOfRow.lean) | two of CORA's `options.nn.refinement_method`s. `'naive'`, the default: `verifySplit`, verification by input splitting, a `true` verdict sound whatever the splitter, stated for any set representation and run at float by route b (`Examples/RunnableFloat.lean`). Details below. cora-issue — CORA's `@neuralNetwork/verify.m` (`'zonotack'`) returns `VERIFIED` with an unsafe input in MATLAB: the children of a dummy split (`isDummySplit`) count as verified; a neuron split remembers `l = 0` or `u = 0` under an interval center; and the activation layer's interval-center offset (`evaluateZonotopeBatch`, [layers.md](layers.md)). A third candidate from CORA.cpp's port, split and ReLU rows that keep the error factors of the first propagation, was not reproduced (see Details). No Lean witness: `SetBasedNet.verify` takes the split as a parameter and has neither the re-propagation nor the interval center. |
| `visLossLandscape` | out-of-scope | n/a — plotting/display |  |

## Details

**`backprop` — the float layer.** float: `IntervalChain.backpropAt` runs CORA's reverse pass at
float, the interval backpropagation `IntervalChain.backprop` on the degenerate pairs `(X, X)` and
`(G, G)`, every layer's rule outward-rounded (a linear layer's `Wᵀ g`, an activation's `σ'(x) ⊙ g`
by the stored derivative enclosure), the forward boxes it needs computed along the chain.
`backpropAt_outer`: for a float chain standing for a smooth real one (`IntervalChain.Encloses`, `IsSmooth`) the
real `Chain.backprop` of the chain of its layers (`Real.IntervalChain.toChain`: `y ↦ W y + b`, `σ`
entrywise) at every point of `X` and every gradient of `G` lies in the box (`backprop_degenerate`:
the real interval run on `(x, x)` is the point run). Only the layer kinds of `IntervalChain`, linear
and entrywise activation.

**`backpropIntervalBatch` — the float layer.** float: the same recursion on boxes of floats
(`Interval.mtimes` of the float `W`, its entrywise `absolute` and their transposes, `halve`, `plus`,
`minus`, `times`, all outward rounded). For a float chain that `Encloses`ly stands for the real one
the real `fwd` and `backprop` values inside the input and gradient boxes lie in the returned boxes,
bound by bound (outer, so the adjoint and derivative statements hold of a value the float result
encloses). An activation is its two stored scalar enclosures (`σE`, `σ'E`), which `EnclosesScalar`
ties to the real `σ`, `σ'`. Given for ReLU
([`reluEnclosure`](../../../src/CORALean/NN/Operations/Basic.lean),
[`reluDerEnclosure`](../../../src/CORALean/NN/Operations/Basic.lean)) and the identity
([`identityDerEnclosure`](../../../src/CORALean/NN/Operations/Basic.lean)), any other activation
needs its own enclosure proof.

**`backpropIntervalBatch` — a ReLU network, no hypothesis left.** The chain
[`IntervalChain.ofReluLayers`](../../../src/CORALean/NN/Operations/IntervalChainOfReluLayersFloat.lean)
builds from layers `{W, b, relu}` (the oracle's) stands for the real ReLU network it reads as
([`IntervalChain.reluReal`](../../../src/CORALean/NN/Operations/Basic.lean): `relu`, its derivative
`1` above zero, `0` elsewhere): the box `[max(l, 0), max(u, 0)]` encloses `relu`, and
[`reluDerEnclosure_encloses`](../../../src/CORALean/NN/Theorems/ReluDerEnclosureEncloses.lean) its
derivative. So
[`IntervalChain.backprop_ofReluLayers_outer`](../../../src/CORALean/NN/Theorems/IntervalChainOfReluLayersFloatBackpropOuter.lean)
is `backprop_outer` with nothing to assume. The derivative box once took `0` at the upper end
unless `0 < u` was certified, which the strict test cannot do below `2⁻⁶⁴`, so a box
`[2⁻⁷⁰, 2⁻⁷⁰]` got the derivative `[0, 0]` against `relu' = 1`; `reluDerEnclosure` takes `0` only
for a certified `u ≤ 0`.

**`computePGDAttack` — CORA.cpp's attacks.** `SetBasedNet.verifyPgd` runs CORA.cpp's attacks of
verify at round-to-nearest. A point it reports lies in a case's box and its float output in a
polytope of that case, every row holding in the reals
([`SetBasedNet.verifyPgd_found`](../../../src/CORALean/NN/Theorems/VerifyPgdFloatFound.lean)), as a
row summed from the left with every step rounded up bounds the real sum
([`sum_mul_le_foldl_addUp_mulUp`](../../../src/CORALean/Global/Float/FoldlDotUp.lean)). It is a
candidate, as the float function it is given is not the real network.

**`calcSensitivity` — CORA.cpp's sums and maxima.** CORA.cpp orders the splits of `verify` by the
Jacobians `S` at each activation: the sums `∑ᵢ |Sᵢⱼ|` and the largest `|Sᵢⱼ|`, at least a floor
([`Real.IntervalChain.sensitivityMagnitudes`](../../../src/CORALean/NN/Operations/IntervalChainSensitivityMagnitudes.lean)).
The float ones are boxes that hold them, for any activation with enclosed values and stored
derivatives
([`IntervalChain.sensitivityMagnitudes_outer`](../../../src/CORALean/NN/Theorems/IntervalChainSensitivityMagnitudesFloatOuter.lean)).

**`getInputNeuronOrder` — the float layer.** Float: `IntervalChain.getInputNeuronOrder` is the same
ranking at float: `in-order` and `snake` the same index lists, `sensitivity` the stable sort of the
neurons by the sensitivity of the float chain (`IntervalChain.sensitivity`, the box in place of
`calcSensitivity`). Each neuron's key the box of its sum of absolute entries over the outputs and,
given `inputSize`, over the channels (the means divide by one positive count, which keeps the
order). It commits to a ranking only when the key boxes of every two neurons are strictly separated
and is `none` otherwise (a certificate: floats cannot decide a comparison of overlapping boxes).
`getInputNeuronOrder_eq`: a returned ranking is the real `getInputNeuronOrder` of the chain of the
layers (`IntervalChain.Encloses`, `IsSmooth`) at every point of the input box. Equality, not the permutation claim
alone.

**`getNormalForm` — the float layer.** Float: the same loop over a network whose weights are boxes
of floats (`Float.WeightNetwork`, `Float.WeightAcc`): `pushLinear` is
`W = layer.W * W; b = layer.W * b + layer.b` by `Interval.matMul` and `Interval.mtimesIntervalMat`,
`pushAffine` is `W = diag(scale) * W; b = scale .* b + offset` by `Interval.matMul` of the diagonal
box and `Interval.times`, every product rounded outward, the identity dropped and an activation
flushing the accumulator. The activation is a scalar interval enclosure of the real function
(`EnclosesScalar`). `normalForm_encloses` (`normalFormAux_encloses` for the loop): if the float
network encloses a real one layer by layer (`WeightNetwork.Encloses`) the float normal form encloses
the real normal form, the real fused weights `W₂ W₁`, `W₂ b₁ + b₂` in the rounded boxes, the real
normal form computing the network's function (`normalForm_eval`). Enclosure, not exactness: the
float fusion cannot be exact.

**`reduceGNNForNode` — the unformalized node.** Not formalized: the source prepends the literal node
`1` with distance `0` to the neighbours `nearest(G,n0,·)` returns, where `n0` is meant if `nearest`
omits its source node as its documentation says (not checked). Its only test uses `n0 = 1`.

**`reduceGNNForNode` — the exact statement.** Exact (`=`): the `L` message-passing steps run on the
nodes within `L - k + 1` hops before step `k` (`n0` alone at the end), the stored
`D̃^(-1/2) Ã D̃^(-1/2)` restricted to the kept rows and columns, give row `n0` of the whole-graph
chain. The per-node layers between two steps are the weights `W`.

**`reduceGNNForNode` — the float layer.** route a — float: the node sets are computed on the edge
test `GNN.support A` of the stored float adjacency (`le`-certified zero, so no nonzero edge is
dropped), enumerated by `orderEmbOfFin`. The steps are `Interval.matMul` on the stored
`D̃^(-1/2) Ã D̃^(-1/2)` given as an interval `P` (CORA restricts the stored matrix, it does not
recompute it). outer: for every real `P` in `P`, weights and features in their intervals, the result
contains a matrix whose rows naming `v` are row `v` of the whole-graph chain. The normalisation
itself is not recomputed at float.

**`reduceGNNForNode` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: no run: needs a GNN with a graph.

**`verify` — the zonotack refinement.** `'zonotack'` with `falsification_method = 'zonotack'`
(Koller et al. ICLR 2026, Alg. 1): `SetBasedNet.verify`, real layer only, on zonotopes: step 1 of
`verify.m`, the `unknown` test, is `inter_ineqs_eq_empty_of_row` (Eq. 8). Step 2.1, the `'zonotack'`
candidates `-sign(A G_y)`, is `zonotackFactors`. Step 3, `aux_refineInputSet` with
`aux_toSetUnsafeInputSet` and `aux_scaleAndOffsetZonotope`, is `encloseUnsafeInputs` (Prop. 2),
the split pieces bounded by `ConZonotope.fourierMotzkinIter` (Prop. 3) and stored as the rescaled
zonotope, an empty piece dropped. The queue (`aux_pop`, `aux_push`) is a list processed one set at a
time, `max_verif_iter` the budget ending in `UNKNOWN`. `VERIFIED` and `FALSIFIED(x)` are sound for
any split covering the factor box (`aux_dimSplitConstraints`, the neuron splits, are parameters).

**`verify` — the float layer, CORA.cpp's order.** `SetBasedNet.verify` of `VerifyFloat.lean` is
CORA.cpp's loop; at round-to-nearest every operation rounds alike and the run is CORA.cpp's, bit for
bit. Its `FALSIFIED(x)` holds at every dtype
([`SetBasedNet.verify_falsified`](../../../src/CORALean/NN/Theorems/VerifyFloatFalsified.lean)):
`x` lies in a case's box and `Φ x` in a polytope of that case, `Φ` being the float function it is
given. Its heuristics choose only the candidates they may
([`SetBasedNet.computeHeuristic_candidate`](../../../src/CORALean/NN/Theorems/VerifyHeuristicFloatCandidate.lean)).

**`verify` — the float `VERIFIED`.** At every sound dtype no input of a case's box has its real
output in a polytope of that case, up to the margin
([`SetBasedNet.verify_verified`](../../../src/CORALean/NN/Theorems/VerifyFloatVerified.lean)), for
any enclosure that keeps the input's weights (`SetBasedNet.EnclosesSharing`), since a child of an
open set holds each of its inputs
([`SetBasedNet.verify_children_cover`](../../../src/CORALean/NN/Theorems/VerifyFloatChildrenCover.lean)).
On a ReLU chain with the oracle's [`ReluLayer.enclosures`](../../../src/CORALean/NN/Operations/ReluLayerEnclosures.lean) no
hypothesis is left
([`SetBasedNet.verify_encloseChain_verified`](../../../src/CORALean/NN/Theorems/VerifyFloatEncloseChainVerified.lean),
by [`ReluLayer.enclosures_encloses`](../../../src/CORALean/NN/Theorems/ReluLayerEnclosuresEncloses.lean)).
The lower bound (8) is rounded down, the error box read, the boxes and the rescaling rounded outward,
a point child kept; at round-to-nearest the same steps run and the rounding terms are zero.

**`verify` — fewer generators.** The theorems hold whichever input dimensions and whichever neurons'
errors get a generator, in the check and in each open set; the other radii go into the error box
([`Zonotope.containsAt_ofRadii`](../../../src/CORALean/NN/Theorems/ZonotopeContainsAtOfRadii.lean)). The oracle takes CORA.cpp's
choices for `num_init_gens` and `num_approx_err`: the gradient of the output interval's F-radius
([`ReluLayer.inputGenerators`](../../../src/CORALean/NN/Operations/ReluLayerInputGenerators.lean)) and the errors times the
sensitivities ([`ReluLayer.slotWeights`](../../../src/CORALean/NN/Operations/ReluLayerSlotWeights.lean)).

**`verify` — any splits, and the ReLU rows.** The splits of an open set come from a parameter of the
run ([`SetBasedNet.SplitChoice`](../../../src/CORALean/NN/Definitions/SetBasedNetSplit.lean)): any linear forms over the factors
of its output set with any cuts. Their pieces cover it, so CORA's scores (`exact_backprop`, the heuristics)
and which neurons they pick need no proof. CORA's ReLU rows (`num_relu_constraints`,
[`ReluLayer.reluRows`](../../../src/CORALean/NN/Operations/ReluLayerReluRows.lean)) hold at the weights of every input of
the set, for any neurons
([`ReluLayer.reluRows_encloseChain`](../../../src/CORALean/NN/Theorems/ReluLayerReluRowsEncloseChain.lean)).

**`verify` — remembered neuron splits.** A child of a split neuron may remember its side of zero, for all
later enclosures and CROWN's bounds of the child (CORA's `aux_setLayerBoundsFromPreviousSplits`, CORA.cpp's
`remember_point_splits_only`). The chain with the neurons held on their sides
([`ReluLayer.hold`](../../../src/CORALean/NN/Operations/ReluLayerHold.lean)) is the network at each input on the sides
([`ReluLayer.hold_chainReal`](../../../src/CORALean/NN/Theorems/ReluLayerHoldChainReal.lean)), and an input on a side meets
its row, raised by the neuron's error
([`ReluLayer.sideRow`](../../../src/CORALean/NN/Operations/ReluLayerSideRow.lean)). Each input of an open box lies in a child
whose sides it is on, so the theorems on `verify` hold whichever splits are remembered.

**`verify` — the order of Fourier-Motzkin.** A pass is a fold of a cut over the rows, and encloses for any cut
that keeps the box's points in a row's halfspace, over the rows in any order
([`ConZonotope.fourierMotzkinPass_outer`](../../../src/CORALean/ContSet/ConZonotope/Float/Theorems/FourierMotzkinPassOuter.lean)). So does
[`ConZonotope.fourierMotzkinPasses_outer`](../../../src/CORALean/ContSet/ConZonotope/Float/Theorems/FourierMotzkinPassesOuter.lean) for
the passes `verify` takes. CORA's order, a row's
sum less its term, is such a cut
([`Interval.contractHalfspaceRowSum_outer`](../../../src/CORALean/ContSet/Interval/Float/Theorems/ContractHalfspaceRowSumOuter.lean)), as is the sum of
the other terms, and `verify` takes either
([`SetBasedNet.VerifyOptions.cut_keepsHalfspace`](../../../src/CORALean/NN/Theorems/VerifyOptionsCutKeepsHalfspace.lean)).

**`verify` — the bounding of the check.** `SetBasedNet.verify` takes the bounding of its check as a
parameter ([`SetBasedNet.Bounding`](../../../src/CORALean/NN/Definitions/SetBasedNetBounding.lean)): any function whose
excluded polytopes the network does not reach (`KeepsReached`) leaves `VERIFIED` sound. With the
zonotope alone it is CORA's `verify.m`
([`SetBasedNet.zonotopeBounding_keepsReached`](../../../src/CORALean/NN/Theorems/SetBasedNetZonotopeBoundingKeepsReached.lean)).

**`verify` — CORA.cpp's bounding `zonotope-alpha`.** CORA.cpp's VNN-COMP presets add to the check
CROWN's backward bound of the rows still open and an ascent of the ReLU slopes, those of the
zonotope's lines ([`ReluLayer.slopeGradient`](../../../src/CORALean/NN/Operations/ReluLayerSlopeGradient.lean)) or those of
CROWN's per row ([`CrownNet.alphaSlopes`](../../../src/CORALean/NN/Operations/CrownNetAlphaSlopes.lean)). CORA has neither.
[`SetBasedNet.crownBounding`](../../../src/CORALean/NN/Operations/SetBasedNetCrownBounding.lean) is that bounding on a ReLU
chain, CORA.cpp's bit for bit at round-to-nearest.

**`verify` — `zonotope-alpha` is sound.** Its `VERIFIED` holds for the real network with no
hypothesis left, whatever the slopes
([`SetBasedNet.verify_crownBounding_verified`](../../../src/CORALean/NN/Theorems/VerifyFloatCrownBoundingVerified.lean)).
The record of the forward pass holds every ReLU's input in its bounds
([`ReluLayer.record_traces`](../../../src/CORALean/NN/Theorems/ReluLayerRecordTraces.lean)), so CROWN's bound of a row holds
at any slopes
([`CrownNet.withNode_backwardBound_le`](../../../src/CORALean/NN/Theorems/CrownNetWithNodeBackwardBoundLe.lean)).

**`verify` — the slopes' gradient is a derivative.** Without rounding, `ReluLayer.encloseChain` at
slopes in `[0, 1]` and with every error a generator is
[`ReluChain.enclose`](../../../src/CORALean/NN/Operations/ReluChainEnclose.lean)
([`ReluLayer.encloseChain_real`](../../../src/CORALean/NN/Theorems/ReluLayerEncloseChainReal.lean)). A function of
that output zonotope with the derivatives `gc` in its center and `gG` in its generators has the
derivative
[`ReluChain.slopeGradient`](../../../src/CORALean/NN/Operations/ReluChainSlopeGradient.lean) in each slope, wherever
no line has a kink
([`ReluChain.slopeGradient_hasDerivAt`](../../../src/CORALean/NN/Theorems/ReluChainSlopeGradientHasDerivAt.lean)). The
float one on brackets holds it, with no hypothesis
([`ReluChain.slopeGradientFloat_outer`](../../../src/CORALean/NN/Theorems/ReluChainSlopeGradientFloatOuter.lean)).

**`verify` — the derivatives of the lines.** For the reverse pass through a sigmoid, tanh or a square
CORA.cpp takes the derivatives of the line's slope, offset and error in the bounds `l < u`. Those of
the sigmoid's secant line, whose error comes from the extremes of `σ(x) - m x`
([`hasDerivAt_approxErrorUp_sigmoid`](../../../src/CORALean/NN/Layers/Theorems/Real/HasDerivAtApproxErrorUpSigmoid.lean),
[`hasDerivAt_approxErrorLow_sigmoid`](../../../src/CORALean/NN/Layers/Theorems/Real/HasDerivAtApproxErrorLowSigmoid.lean), by
Danskin's theorem, [`hasDerivAt_sSup`](../../../src/CORALean/Global/HasDerivAtSSup.lean)), need no further hypothesis, except `|l| ≠ |u|` for the rounding's share
([`secantLineJacobian_isDerivativeOf`](../../../src/CORALean/NN/Layers/Theorems/Real/SecantLineJacobianIsDerivativeOf.lean)).

**`verify` — the derivatives of the other lines.** Singh's line
has a kink where the ends have the same derivative
([`singhLineJacobian_isDerivativeOf`](../../../src/CORALean/NN/Layers/Theorems/Real/SinghLineJacobianIsDerivativeOf.lean)), the square's
has none
([`squareChordTangentRelaxation_lineJacobian`](../../../src/CORALean/NN/Layers/Theorems/SquareChordTangentRelaxationLineJacobian.lean)). The
float ones on brackets hold them, the secant's where the width rounded down is above zero
([`secantLineJacobianFloat_outer`](../../../src/CORALean/NN/Theorems/SecantLineJacobianFloatOuter.lean),
[`singhLineJacobianFloat_outer`](../../../src/CORALean/NN/Theorems/SinghLineJacobianFloatOuter.lean),
[`squareLineJacobianFloat_outer`](../../../src/CORALean/NN/Theorems/SquareLineJacobianFloatOuter.lean)), and tanh's follow
([`LineJacobian.IsDerivativeOf.doubled`](../../../src/CORALean/NN/Layers/Theorems/LineJacobianIsDerivativeOfDoubled.lean)).

**`verify` — splits of ReLUs with CROWN's bound.** CORA.cpp's `refinement_method` `"crown-bab"`, which
CORA does not have, is
[`SetBasedNet.verifyCrownBab`](../../../src/CORALean/NN/Operations/VerifyCrownBab.lean), CORA.cpp's bit for bit at
round-to-nearest: per box CROWN's bounds of the layers' inputs
([`CrownNet.tighten_layerBounds_hold`](../../../src/CORALean/NN/Theorems/CrownNetTightenLayerBoundsHold.lean)), the zonotope at them, its errors'
generators only at crossing neurons
([`CrownNet.enclose_containsAt`](../../../src/CORALean/NN/Theorems/CrownNetEncloseContainsAt.lean)), and per open polytope a
branch and bound over the signs of ReLU neurons
([`CrownNet.crownBab`](../../../src/CORALean/NN/Operations/CrownNetCrownBab.lean)).

**`verify` — splits of ReLUs are sound.** A node's bound is CROWN's with a multiplier at least zero per
split, weak duality over the node's inputs, at any slopes and multipliers
([`CrownNet.withNode_backwardBound_le`](../../../src/CORALean/NN/Theorems/CrownNetWithNodeBackwardBoundLe.lean)), and every
input of a node lies in one of its children
([`CrownNet.meets_split`](../../../src/CORALean/NN/Theorems/CrownNetMeetsSplit.lean)). So a run that ends verified proves the
property of the real network
([`SetBasedNet.verifyCrownBab_verified`](../../../src/CORALean/NN/Theorems/VerifyCrownBabVerified.lean)), and a point it
reports is a counterexample of the float one
([`SetBasedNet.verifyCrownBab_falsified`](../../../src/CORALean/NN/Theorems/VerifyCrownBabFalsified.lean)). Every polytope has its
own number of rows; one of a single row is searched on its affine forms first, whatever the others have, as in CORA.cpp.

**`verify` — splits of ReLUs on a frozen zonotope.** CORA.cpp's `refinement_method` `"relu-bab"`, which
CORA does not have, is
[`SetBasedNet.verifyReluBab`](../../../src/CORALean/NN/Operations/VerifyReluBab.lean): the root's zonotope stays, and a node bounds
the property over its factors. A split neuron adds the rows of its side of zero, an unsplit one the faces
of its triangle ([`FrozenNet.reluBab`](../../../src/CORALean/NN/Operations/FrozenNetReluBab.lean)).

**`verify` — the frozen zonotope is sound.** One choice of weights holds the output and the input and output of
every crossing neuron ([`CrownNet.freeze_holds`](../../../src/CORALean/NN/Theorems/CrownNetFreezeHolds.lean)), and weak duality
holds at any multipliers at least zero ([`weakDualBound_le`](../../../src/CORALean/NN/Theorems/WeakDualBoundLe.lean)). So a run that
ends verified proves the property of the real network, whatever the order of the splits, the slopes and the
multipliers ([`SetBasedNet.verifyReluBab_verified`](../../../src/CORALean/NN/Theorems/VerifyReluBabVerified.lean)).
Here too every polytope has its own number of rows.

**`verify` — skip connections.** A network that is an acyclic graph with additions
([`ReluGraph`](../../../src/CORALean/NN/Definitions/ReluGraph.lean)) is a list of layers that carry on the
outputs still read, their ReLUs leaving these as they are
([`ReluGraph.layers`](../../../src/CORALean/NN/Operations/ReluGraphLayers.lean)), with CORA.cpp's order of operations. The
list has the graph's output at every input
([`ReluGraph.layers_chainReal`](../../../src/CORALean/NN/Theorems/ReluGraphLayersChainReal.lean)), so each verdict above holds
for the graph with no further hypothesis
([`SetBasedNet.verify_encloseChain_graph_verified`](../../../src/CORALean/NN/Theorems/VerifyFloatEncloseChainGraphVerified.lean),
[`SetBasedNet.verify_crownBounding_graph_verified`](../../../src/CORALean/NN/Theorems/VerifyFloatCrownBoundingGraphVerified.lean),
[`SetBasedNet.verifyCrownBab_graph_verified`](../../../src/CORALean/NN/Theorems/VerifyCrownBabGraphVerified.lean),
[`SetBasedNet.verifyReluBab_graph_verified`](../../../src/CORALean/NN/Theorems/VerifyReluBabGraphVerified.lean)).

**`verify` — a box without an input on its sides.** A box that remembers a split neuron's side can lie wholly on
the other side. The check then verifies it
([`SetBasedNet.dropEmpty`](../../../src/CORALean/NN/Operations/SetBasedNetDropEmpty.lean)): no input of the box is on its
sides ([`ReluLayer.sidesEmpty_sound`](../../../src/CORALean/NN/Theorems/ReluLayerSidesEmptySound.lean)), so nothing it excludes
is reached ([`SetBasedNet.dropEmpty_keepsReached`](../../../src/CORALean/NN/Theorems/SetBasedNetDropEmptyKeepsReached.lean)),
[`SetBasedNet.closeEmpty_keepsReached`](../../../src/CORALean/NN/Theorems/SetBasedNetCloseEmptyKeepsReached.lean)). With `zonotope-alpha` such
a box is closed before the steps on the slopes ([`SetBasedNet.closeEmpty`](../../../src/CORALean/NN/Operations/SetBasedNetCloseEmpty.lean)), as in CORA.cpp.

**`verify` — the root by its moved inputs.** CORA.cpp's `lean_root_check` bounds a case's box once by the zonotope of the
inputs with a positive radius, on a graph with any activations. A box it verifies has no unsafe input
([`GraphNet.rootSafe_sound`](../../../src/CORALean/NN/Theorems/GraphNetRootSafeSound.lean)).

**`verify` — derivatives and the step through a product.** The backward passes take a row through the derivative of a layer.
Neuron by neuron it is [`ActivationName.deriv`](../../../src/CORALean/NN/Layers/Definitions/ActivationNameDeriv.lean), the derivative away from the kinks
([`ActivationName.fn_hasDerivAt`](../../../src/CORALean/NN/Layers/Theorems/ActivationNameFnHasDerivAt.lean)), and
[`ActivationName.derivRange`](../../../src/CORALean/NN/Layers/Operations/ActivationNameDerivRange.lean) encloses it over a box
([`ActivationName.derivRange_mem`](../../../src/CORALean/NN/Layers/Theorems/ActivationNameDerivRangeMem.lean)). A product `[a; b]` has the partial derivatives
`[b; a]` ([`productDerivative_hasDerivAt`](../../../src/CORALean/NN/Layers/Theorems/ProductDerivativeHasDerivAt.lean)). A row before a product, taken through the line of
its set, is a lower bound of the row after it ([`productLineBackward`](../../../src/CORALean/NN/Layers/Operations/ProductLineBackward.lean),
[`productLineBackward_le`](../../../src/CORALean/NN/Layers/Theorems/ProductLineBackwardLe.lean), and for any line of the
product [`productBackward_le`](../../../src/CORALean/NN/Layers/Theorems/ProductBackwardLe.lean)).

**`verify` — a product's planes and copied bounds.** The ascent on the product's planes takes a row through any mix of the set's line
and McCormick's planes; the bound of every step holds
([`productSetPlaneBackward_le`](../../../src/CORALean/NN/Layers/Theorems/ProductSetPlaneBackwardLe.lean), for any planes
[`productPlaneBackward_le`](../../../src/CORALean/NN/Layers/Theorems/ProductPlaneBackwardLe.lean)). A neuron takes the bounds of another over as they are
where both pick the same row of the data ([`CrownNet.sameForm`](../../../src/CORALean/NN/Operations/CrownNetSameForm.lean),
[`CrownNet.sameForm_traces`](../../../src/CORALean/NN/Theorems/CrownNetSameFormTraces.lean)). Two rows that a pass computed can agree by rounding: then the bound
of the difference has to be added ([`CrownNet.copiedBound_holds`](../../../src/CORALean/NN/Theorems/CrownNetCopiedBoundHolds.lean)).

**`verify` — the boxes and the chunks.** CORA.cpp bounds the property's box joined with its ends rounded to binary32
([`SetBasedNet.outerBox`](../../../src/CORALean/NN/Operations/SetBasedNetOuterBox.lean)), and a property of many cases in chunks
([`SetBasedNet.caseChunks`](../../../src/CORALean/NN/Operations/SetBasedNetCaseChunks.lean)). A verdict is a claim on the box of every case
([`SetBasedNet.HoldsOnBoxes`](../../../src/CORALean/NN/Definitions/SetBasedNetHoldsOnBoxes.lean)). One on larger boxes is one on the property's
([`SetBasedNet.HoldsOnBoxes.mono`](../../../src/CORALean/NN/Theorems/SetBasedNetHoldsOnBoxesMono.lean),
[`SetBasedNet.holdsOnBoxes_of_outerBox`](../../../src/CORALean/NN/Theorems/SetBasedNetOuterBoxHolds.lean)), and one on every chunk is one on all cases
([`SetBasedNet.holdsOnBoxes_of_caseChunks`](../../../src/CORALean/NN/Theorems/SetBasedNetCaseChunksHolds.lean)), as for any parts that
hold every case ([`SetBasedNet.holdsOnBoxes_of_chunks`](../../../src/CORALean/NN/Theorems/SetBasedNetChunksHolds.lean)).
The searches start there ([`SetBasedNet.outerCenter_holds`](../../../src/CORALean/NN/Theorems/SetBasedNetOuterCenterHolds.lean)); a counterexample is
searched among the binary32 numbers of the box ([`SetBasedNet.innerBox`](../../../src/CORALean/NN/Operations/SetBasedNetInnerBox.lean)), moved into the
box itself and evaluated there ([`SetBasedNet.confirm`](../../../src/CORALean/NN/Operations/SetBasedNetConfirm.lean),
[`SetBasedNet.confirm_sound`](../../../src/CORALean/NN/Theorems/SetBasedNetConfirmSound.lean), [`SetBasedNet.checkPoints_confirmed`](../../../src/CORALean/NN/Theorems/SetBasedNetCheckPointsConfirmed.lean)).

**`verify` — a counterexample.** The search reports a point and its output, found by any means. The point is checked on the
network itself: it lies in the box of a case, and every output in the box that
[`NamedNet.evaluateBox`](../../../src/CORALean/NN/Operations/NamedNetEvaluateBox.lean) encloses there
([`NamedNet.evaluateBox_encloses`](../../../src/CORALean/NN/Theorems/NamedNetEvaluateBoxEncloses.lean)) lies in a polytope of that case
([`NamedNet.violatesAt`](../../../src/CORALean/NN/Operations/NamedNetViolatesAt.lean)). The exact network, its activations the functions of
their names, then violates the property
([`NamedNet.violatesAt_sound`](../../../src/CORALean/NN/Theorems/NamedNetViolatesAtSound.lean)).

**`verify` — the verdict.** CORA.cpp runs a check of the root boxes, an attack, the branch and bound and the attack again; the first
answer that is `unsat`, or a point that the check accepts, is the verdict
([`NamedNet.combineVerdicts`](../../../src/CORALean/NN/Operations/NamedNetCombineVerdicts.lean)). `unsat` holds on every box if each step that
answers it has proven that, and the point of a `sat` violates the property, whatever the steps are
([`NamedNet.combineVerdicts_sound`](../../../src/CORALean/NN/Theorems/NamedNetCombineVerdictsSound.lean)). A branch and bound in chunks
([`SetBasedNet.chunksVerdict`](../../../src/CORALean/NN/Operations/SetBasedNetChunksVerdict.lean)) is verified if every chunk is and no case is left
out ([`SetBasedNet.chunksVerdict_verified`](../../../src/CORALean/NN/Theorems/SetBasedNetChunksVerdictVerified.lean)).

**`verify` — lines of further layers.** CORA.cpp's verification bounds a floor layer by
[`floorRelaxation`](../../../src/CORALean/NN/Layers/Operations/FloorRelaxation.lean), a product `a b` on a row by a mix of
its set's line and McCormick's planes
([`productSetPlane_holds`](../../../src/CORALean/NN/Layers/Theorems/ProductSetPlaneHolds.lean)), and a softmax from above by a line
in the inputs of its exponentials
([`softmaxUpperLine_holds`](../../../src/CORALean/NN/Layers/Theorems/SoftmaxUpperLineHolds.lean)). CORA has none of these.

**`verify` — max pooling and windows.** A max pooling is such a graph, ReLUs of differences and additions
([`Real.GraphNet.maxPool_eval`](../../../src/CORALean/NN/Theorems/GraphNetMaxPoolEval.lean)), and a convolution a matrix.
CROWN's windows (`relu_bab_crown_windows`) bound a neuron on the net of the pixels that it reads
([`Conv2dGeometry.reads`](../../../src/CORALean/NN/Layers/Operations/Conv2dGeometryReads.lean),
[`CrownNet.window`](../../../src/CORALean/NN/Operations/CrownNetWindow.lean)). That net computes the values of the whole one at its slots
([`CrownNet.window_traces`](../../../src/CORALean/NN/Theorems/CrownNetWindowTraces.lean)), so its bounds hold of the neuron
([`CrownNet.windowBounds_holds`](../../../src/CORALean/NN/Theorems/CrownNetWindowBoundsHolds.lean)). Sigmoid and tanh layers have no run here.

**`verify` — a search in float32, the bound in float64.** CORA.cpp takes the steps on the slopes and
multipliers, and picks the neuron to split (`crown_bab_fsb`), by any means it likes; the run gets them as guides
([`CrownBab.Guides`](../../../src/CORALean/NN/Definitions/CrownBabGuide.lean)). A node is bounded once at the clamped
numbers ([`CrownNet.guidedBound_holds`](../../../src/CORALean/NN/Theorems/CrownNetGuidedBoundHolds.lean)), so the two
theorems above and the one below hold for every guide: only the bounds in the run's own dtype decide.

**`verify` — splits on the affine forms.** With `affine_bab` CORA.cpp first searches a polytope of one
row on the root's affine forms: one slope per ReLU makes every neuron's input and the row affine in
factors in `[-1, 1]` ([`CrownNet.affineForms_hold`](../../../src/CORALean/NN/Theorems/CrownNetAffineFormsHold.lean)), and
a node replaces the factor of each split neuron by its form
([`CrownNet.affineBab`](../../../src/CORALean/NN/Operations/CrownNetAffineBab.lean)). By weak duality any order of the
splits, slopes and multipliers are sound
([`CrownNet.affineBab_verified`](../../../src/CORALean/NN/Theorems/CrownNetAffineBabVerified.lean)). The numbers of the
forms are kept between two floats ([`Bracket`](../../../src/CORALean/NN/Definitions/Bracket.lean)), equal at
round-to-nearest, where the run is CORA.cpp's.

**`verify` — CORA.cpp's rounding (counterexample).** CORA.cpp's order as it was, every operation
rounded up and the error box unread, is the model `SetBasedNet.verifyCora`. Its `VERIFIED` is wrong
at `dyadic:2` on the identity network: the lower bound (8), rounded up, excludes a polytope that the
input `x = 1` of the box reaches
([`SetBasedNet.verifyCora_counterexample`](../../../src/CORALean/NN/Counterexamples/VerifyCora.lean)).

**`verify` — not modelled.** Not modelled: one refinement per set where `aux_refineInputSet` repeats
it `refinement_max_iter` times with re-propagation, safe-set (`safeSet`) and union specifications,
the ReLU tightening constraints, the input-side
polytope `A_in`, `b_in`, batching, GPU and the timeout, and the `'fgsm'` and `'center'`
falsifications.

**`verify` — CORA's stale rows (candidate).** Found by CORA.cpp's port of `verify.m` (its
`docs/nn_verification.md`, the soundness table) and witnessed there on random 2-input ReLU
networks. First, `aux_refineInputSet` rescales the split rows `C` and the ReLU rows `At` in every
refinement iteration, but the propagations after the first put new error factors under the same
columns, so the rows bound factors they were not computed for. CORA.cpp repairs it, always, by
keeping only the input factors after every iteration and moving the error factors' share into the
offsets, as `Float.SetBasedNet.verify` does on every pass.

**`verify` — dummy splits.** `isDummySplit` marks a set without a split neuron. Its children are
counted as verified (`isVerified = ... | isDummySplit`), although nothing was shown for them, and
the flags are tiled with `repmat` over children that `aux_convertSplitConstraints` orders by
`repelem`, so other sets' children are marked. CORA.cpp drops only the duplicate child and refines
the other.

**`verify` — split bounds under an interval center.** `aux_refineInputSet` remembers a neuron split
as `l = 0` or `u = 0` (`aux_setLayerBoundsFromPreviousSplits`). Under `options.nn.interval_center`
the split hyperplane is at the middle of the neuron's center interval, so on a child the bound does
not follow. CORA.cpp remembers the bound only at a point center.

**`verify` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): partly confirmed
(`experiments/cora-bugs/runs/run18.m`, `CHECKS_ENABLED` false). On `[-1,1]^2`, unsafe set
`y1 - y2 <= t`, the VNN-COMP defaults with `falsification_method = 'center'`, one neuron split and
eight ReLU rows, CORA's `verify` returns `VERIFIED` and its `evaluate` puts a sampled input in the
unsafe set. Dummy splits (confirmed): networks 10 and 31 with every error a generator, e.g. 10 at
`x = (-0.025622, 0.994755)`, `y1 - y2 = 0.589223 <= 0.59062`; with the dummy repair `verify` returns
`COUNTEREXAMPLE`, and the repair removes all 13 wrong verdicts of 300 networks.

**`verify` — MATLAB run, interval center.** Split bounds (confirmed): networks 5, 40 and 53 with
three errors as generators (interval center), e.g. 5 at `x = (-0.356561, 0.771509)`,
`y1 - y2 = 0.265712 <= 0.266986`. The sets that hold `x` last remember `u = 0` for a neuron whose
input at `x` is `0.47`; without the memory `verify` returns `COUNTEREXAMPLE` (3 of the 9 wrong verdicts of 60 networks).
Stale rows (not reproduced): the row repair removes no wrong verdict in 360 runs, and CORA.cpp's own witness options
(gradient heuristics with three error generators) stop with an error in
`nnLinearLayer/backpropZonotopeBatch` (l. 207), which reads `c(:,2,:)` of a point center.

**`verify` — MATLAB run, the fourth step.** Networks 7, 25 and 43 with an interval center and input
splits only (no neuron split, no ReLU row) return `VERIFIED` too (with the splits, these and 1, 14
and 38 are the other 6 of the 9), e.g. 7 at
`x = (-0.349041, -0.102572)`, `y1 - y2 = -0.921342 <= -0.92027`, with all three repairs and in
double precision. The first refinement drops `x`: at the factors of `x` the unsafe row is violated
by `0.0349`, because the output zonotope of the interval-center propagation does not hold
`evaluate(x)` there.

**`verify` — the fourth step located.** Traced in network 7 (`experiments/cora-bugs/runs/run19.m`),
the first ReLU layer loses `x`: of its 8 neurons, 1, 7 and 8 get error generators, and neuron 5
(input `[-0.90266, 0.66757]`, slope `0.42514`, errors `[0, 0.38376]`, input `0.00007` at `x`) gets
`[0.19191, 0.57566]` at the factors of `x`, where `[0.00003, 0.38376]` is right. That is the shift
by `(el + eu)/2` of `@nnActivationLayer/evaluateZonotopeBatch` (row `evaluateZonotopeBatch` of
[layers.md](layers.md)); neurons 2 and 3 lose `x` the same way.

**`verify` — MATLAB run, with the offset repaired.** With `nn/patchOffset.m` alone, networks 7, 25
and 43 (`'v2-input'`) and 5, 40 and 53 (`'v2'`) return `COUNTEREXAMPLE`, and with it and all three
repairs as well. With the split-bound repair alone 5, 40 and 53 return `COUNTEREXAMPLE` and 7, 25,
43 `VERIFIED`. So the verdicts of 5, 40 and 53 do not separate the split bounds from the offset;
the split bounds stay confirmed by the remembered `u = 0` at a neuron input of `0.47`.

**`nonlinearSysDT` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: no run: needs an elementwise affine network converted by nonlinearSysDT.
