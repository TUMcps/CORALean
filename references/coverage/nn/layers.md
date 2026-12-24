# nn/layers

CORA methods of `nn/layers/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NN/`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `backpropZonotopeBatch` | out-of-scope | n/a — solver-dependent | the activation layer's step of that training loop (slope held constant without `exact_backprop`; with it, a gradient of the slope and of the approximation-error generator choice, and a stored slope update `dm`); not a derivative of one function of the zonotope, and no guarantee about a set |
| `computeApproxPoly` | float | [`sigmoidPolyRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/SigmoidPolyRelaxationEncloses.lean), [`sigmoidPolyRelaxation`](../../../src/CORALean/NN/Layers/Operations/SigmoidPolyRelaxation.lean), [`tanhPolyRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/TanhPolyRelaxationEncloses.lean), [`tanhPolyRelaxation`](../../../src/CORALean/NN/Layers/Operations/TanhPolyRelaxation.lean), [`sigmoidRegressionRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/SigmoidRegressionRelaxationEncloses.lean), [`sigmoidRegressionRelaxation`](../../../src/CORALean/NN/Layers/Operations/SigmoidRegressionRelaxation.lean), [`Layer.tanhRegression_encloses`](../../../src/CORALean/NN/Layers/Theorems/TanhRegressionEncloses.lean), [`sigmoidRegressionExactRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`sigmoidRegressionExactRelaxation`](../../../src/CORALean/NN/Layers/Operations/SigmoidRegressionExactRelaxation.lean), [`Layer.tanhRegressionExact_encloses`](../../../src/CORALean/NN/Layers/Theorems/TanhRegressionExactEncloses.lean), [`sigmoidSecantRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/SigmoidSecantRelaxationEncloses.lean), [`tanhSecantRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/TanhSecantRelaxationEncloses.lean), [`PolyRelaxation.ofAffineConj_encloses`](../../../src/CORALean/NN/Layers/Theorems/PolyRelaxationOfAffineConjEncloses.lean) | route b — any `FloatOps 𝕋`; at order 1 the default `'regression'` is `sigmoidRegression(Exact)Relaxation`, `'bounds'` is `sigmoidSecantRelaxation`. `sigmoidPolyRelaxation` computable: the fit `c` is data (any stored coefficients), the error a certified bound from the sigmoid enclosure, a stored derivative bracket and a checked grid, so the sigmoid lies within `error` of the stored polynomial at every real point of the box. cora-issue — CORA's `@nnActivationLayer/computeApproxPoly.m` takes, for `poly_method = 'singh'` and order 1, the DeepZ transformer of [Singh et al., NeurIPS 2018, Thm. 3.2](../../2018/singh-neurips-deepz.md) — `lambda = min(df(l), df(u))`, `mu1`, and the error `d = mu2` returned unchecked — for every layer with `monotonicity` set, which `nnActLayerFromHandle` lets a caller set for any monotone function ([`deepZSShape_cube_not_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/DeepZSShapeCubeNotEncloses.lean), [`NN.evaluateSinghCora_misses_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/Real/EvaluateSinghCora.lean)). |
| `evaluateConZonotope` | float | [`Layer.reluStar_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReluStarEncloses.lean), [`StarSet.reluNeuron_outer`](../../../src/CORALean/NN/Layers/Theorems/StarSetReluNeuronOuter.lean), [`StarSet.rowBounds_mem`](../../../src/CORALean/ContSet/StarSet/Real/Theorems/RowBoundsMem.lean), [`StarSet.coraRowBounds_unsound`](../../../src/CORALean/NN/Layers/Counterexamples/StarSetCoraRowBounds.lean), [`Layer.reluStar`](../../../src/CORALean/NN/Layers/Operations/ReluStar.lean) · float: [`Layer.reluStarFloat_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReluStarFloatEncloses.lean), [`StarSet.reluNeuron_outer`](../../../src/CORALean/NN/Layers/Theorems/StarSetFloatReluNeuronOuter.lean), [`StarSet.rowBounds_mem`](../../../src/CORALean/ContSet/StarSet/Float/Theorems/RowBoundsMem.lean), [`StarSet.chordRow_holds`](../../../src/CORALean/NN/Layers/Theorems/StarSetFloatChordRowHolds.lean), [`Layer.reluStarFloat`](../../../src/CORALean/NN/Layers/Operations/ReluStarFloat.lean), [`StarSet`](../../../src/CORALean/ContSet/StarSet/Float/StarSet.lean) | route a. cora-issue — CORA's `@nnReLULayer/evaluateConZonotopeNeuron` (`nn/layers/nonlinear/nnReLULayer.m`) bounds the neuron over the factor box `[l_, u_]` with `c_ = c(j) + 0.5 * G(j,:) * (u_ - l_)`, `G_ = 0.5 * G(j,:) * diag(u_-l_)`, `l = c_ - sum(abs(G_))`, `u = c_ + sum(abs(G_))`; For `c = 0`, `G = [1; -1]`, `l_ = -1`, `u_ = 1` neuron 1 gets `[0, 2]` instead of `[-1, 1]`, `0 <= l` and the step leaves the set unchanged, although the point `α = -1`, `(0, 1)` after the ReLU at neuron 1, is not on the line `x₂ = -x₁` (run in MATLAB, see Details). Formalized with the center `(l_ + u_)/2` (`StarSet.rowBounds`, `StarSet.reluNeuron_outer`, `Layer.reluStar_encloses`); the code's bounds are `StarSet.coraRowBounds`. Details below. |
| `evaluatePolyZonotope` | float | [`Layer.activationPoly_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationPolyEncloses.lean), [`Layer.sigmoidPoly_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.activationPoly`](../../../src/CORALean/NN/Layers/Operations/ActivationPoly.lean), [`Layer.activationGI_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationGIEncloses.lean), [`Layer.activationGI`](../../../src/CORALean/NN/Layers/Operations/ActivationGI.lean) | route b — soundness stated for any `FloatOps 𝕋`, the layer pinned to `Float.PolyZonotope` (the only representation closed under `evalPoly`); activation layers only. `add_approx_error_to_GI` is `Layer.activationGI`: the error of a relaxation as a zonotope in the independent generators (`OfInterval.polyIndep`), where `Layer.activation` keeps it in the error box |
| `evaluatePolyZonotopeNeuron` | float | [`PolyZonotope.evalPowers_outer`](../../../src/CORALean/ContSet/PolyZonotope/Float/Theorems/EvalPowersOuter.lean), [`PolyZonotope.evalPowers`](../../../src/CORALean/ContSet/PolyZonotope/Float/Operations/EvalPowers.lean), [`PolyZonotope.evalPowersList_value`](../../../src/CORALean/ContSet/PolyZonotope/Real/Theorems/EvalPowersListValue.lean), [`Layer.activationPowers_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationPowersEncloses.lean), [`Layer.activationPowers`](../../../src/CORALean/NN/Layers/Operations/ActivationPowers.lean), [`Layer.activationPoly_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationPolyEncloses.lean), [`Layer.activationPoly`](../../../src/CORALean/NN/Layers/Operations/ActivationPoly.lean) | route b — soundness stated for any `FloatOps 𝕋`, the layer pinned to `Float.PolyZonotope`; one fit per neuron, the soundness of each being `PolyRelaxation.Encloses` (the coefficients and the error `d` are data, their soundness assumed). `evalPowers` is CORA's squaring recursion `x^i = x^{i1} x^{i2}` with its generator layout, with the full cross term of a dependent and an independent generator; the values are CORA's doubles and a midpoint-radius bound of their rounding goes into the box. `Layer.activationPowers` is the layer by these powers (oracle layer `poly`), `Layer.activationPoly` the same layer by Horner's rule |
| `evaluateTaylm` | float | [`Layer.activationTaylm_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationTaylmEncloses.lean), [`Layer.activationTaylm`](../../../src/CORALean/NN/Layers/Operations/ActivationTaylm.lean), [`TaylmArray`](../../../src/CORALean/NN/Layers/Definitions/TaylmArray.lean), [`Layer.activationTaylmFit`](../../../src/CORALean/NN/Layers/Operations/ActivationTaylmFit.lean), [`Layer.activationTaylmFit_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationTaylmFitEncloses.lean), [`Layer.affineTaylm`](../../../src/CORALean/NN/Layers/Operations/AffineTaylm.lean), [`Layer.affineTaylm_encloses`](../../../src/CORALean/NN/Layers/Theorems/AffineTaylmEncloses.lean), [`reluSinghQuadRelaxation`](../../../src/CORALean/NN/Layers/Operations/ReluSinghQuadRelaxation.lean), [`reluSinghQuadRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReluSinghQuadRelaxationEncloses.lean | route b — soundness stated for any `FloatOps 𝕋`, the layer pinned to a column of float Taylor models over shared variables (`TaylmArray`). Per neuron `c₀ + [-d, d] + Σ_{k≥1} c_k · input^k` by `Taylm.pow` and exact scalings, the fit `(c, d)` on the range of the input model taken from the supplied `PolyRelaxation` (CORA's `computeApproxPoly` is not computed here, as for `evaluatePolyZonotope`); the other layers' `evaluateTaylm` (reshape, ...) are not given, the linear one only in CORA.cpp's order. CORA.cpp's order (oracle op `neuralNetwork.evaluateTaylm`): the affine layer as CORA.cpp's `aux_affine` (`scale`, `plusMerged`, `plusScalar`), the neuron as its `aux_neuron` (`constSparse` + `fromRange(-d, d)`, then the powers up to the fit's degree on the box), at order 1 the zonotope line, at order 2 for ReLU at `singh` the parabola with a closed-form vertex error |
| `evaluateZonotopeBatch` | float | [`Layer.Encloses.image_subset`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer`](../../../src/CORALean/NN/Layers/Layer.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it; one set per call, the batch being a vectorisation of the same enclosure. cora-issue — CORA's `nn/layers/nonlinear/@nnActivationLayer/evaluateZonotopeBatch.m` cuts `dDimsIdx` to its first `dn` rows (l. 133) before it takes `notdDimsIdx` from it (l. 136), so `offset(notdDimsIdx) = 0` (l. 170) never runs. Under `options.nn.interval_center` every neuron whose approximation error has no generator gets its center interval shifted by `(el + eu)/2`, and the image of a point can lie outside the output set (run in MATLAB, see Details). No Lean witness: `Layer` has no interval center. Details below. |
| `findRegionPolys` | float | [`findRegionPolys_cover`](../../../src/CORALean/NN/Layers/Theorems/FindRegionPolysCover.lean), [`findRegionPolys`](../../../src/CORALean/NN/Layers/Operations/FindRegionPolys.lean), [`findRegionLoop_cover`](../../../src/CORALean/NN/Layers/Theorems/FindRegionLoopCover.lean), [`findRegionLoop`](../../../src/CORALean/NN/Layers/Operations/FindRegionLoop.lean) | route b — stated for any `FloatOps 𝕋`; runs at `Dyadic` (`RunnableFloat.findRegionPolysRun`). Outer: given a fit `F`, a sound `PolyRelaxation` of `σ` at every order (standing for `computeApproxPoly` with `regression` and `computeApproxError`, the real fit being `polyFit`), and enclosing end polynomials, the returned regions cover the line, each polynomial within its error of `σ` on its region, and every found region has error at most `tol`. The bisection is bounded by `fuel` (`none` is `CORA:notConverged`); the progress printing and the final sort by `l` are not modelled |
| `getMergeBuckets` | float | [`ActivationKind.mergeValues`](../../../src/CORALean/NN/Operations/ActivationKindMergeValues.lean), [`ActivationKind.mergeValues_iff`](../../../src/CORALean/NN/Theorems/ActivationKindMergeValuesIff.lean) | route b (scalar-free) — exact: the listed integers are exactly the finite limits at `-∞` and `+∞` of the activation (`{0}` ReLU, `{0, 1}` logistic, `{-1, 1}` tanh); only these three activations are covered, over `ActivationKind.fn`, a real specification function |
| `instantiateFromString` | out-of-scope | n/a — matlab-runtime | string to layer constructor dispatch |
| `nnActLayerFromHandle` | float | [`ActivationLayer.of_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationLayerOfEncloses.lean), [`ActivationLayer.of`](../../../src/CORALean/NN/Layers/Operations/ActivationLayerOf.lean) | route b — soundness stated for any `FloatOps 𝕋`; the activation function is a relaxation proved sound for `σ`, not a MATLAB function handle; cora-issue — CORA's `nn/+nnHelper/minMaxDiffOrder.m` (l. 48-60), for a layer with `monotonicity >= 2` and a linear polynomial, evaluates `f - p` at `xs = [l,u]` and adds the interior extremum `fzero(ddiff, [l u])` of `ddiff = df - coeffs(1)` only `if ddiff(l) * ddiff(u) > 0` ([`Layer.minMaxDiffOrder_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/MinMaxDiffOrderCora.lean)). Details below. |
| `nnActivationLayer` | float | [`Layer.activation_encloses`](../../../src/CORALean/NN/Layers/Theorems/ActivationEncloses.lean), [`Layer.activation`](../../../src/CORALean/NN/Layers/Operations/Activation.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnAvgPool2DLayer` | float | [`Layer.avgPool_encloses`](../../../src/CORALean/NN/Layers/Theorems/AvgPoolEncloses.lean), [`Layer.avgPool`](../../../src/CORALean/NN/Layers/Operations/AvgPool.lean), [`Layer.avgPoolStencil`](../../../src/CORALean/NN/Layers/Operations/AvgPoolStencil.lean), [`Layer.avgPoolStencil_encloses`](../../../src/CORALean/NN/Layers/Theorems/AvgPoolStencilEncloses.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnBatchNormLayer` | float | [`Layer.batchNorm_encloses`](../../../src/CORALean/NN/Layers/Theorems/BatchNormEncloses.lean), [`Layer.batchNorm_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/BatchNormEncloses.lean), [`Layer.batchNorm`](../../../src/CORALean/NN/Layers/Operations/BatchNorm.lean), [`Layer.batchNormFold`](../../../src/CORALean/NN/Layers/Operations/BatchNormFold.lean), [`Layer.batchNormFold_encloses`](../../../src/CORALean/NN/Layers/Theorems/BatchNormFoldEncloses.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnCompositeLayer` | float | [`Layer.comp_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.comp`](../../../src/CORALean/NN/Layers/Operations/Basic.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `nnConv2DLayer` | float | [`Layer.conv_encloses`](../../../src/CORALean/NN/Layers/Theorems/ConvEncloses.lean), [`Layer.conv`](../../../src/CORALean/NN/Layers/Operations/Conv.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`); cora-issue — CORA's `nn/layers/linear/nnConv2DLayer.m`, `evaluateZonotopeBatch` with `options.nn.interval_center` (l. 182-185), sanitizes the center bounds "to prevent interval constructor crash" by `if any(cl > cu,'all'); t = cl; cl = min(t,cu); cu = max(t,t); end` ([`Layer.conv2DSanitise_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/Conv2DSanitiseCora.lean)). Details below. |
| `nnConvTranspose2DLayer` | float | [`Layer.conv2dTranspose_encloses`](../../../src/CORALean/NN/Layers/Theorems/Conv2dTransposeEncloses.lean), [`Layer.conv2dTranspose`](../../../src/CORALean/NN/Layers/Operations/Conv2dTranspose.lean), [`Layer.convTranspose_encloses`](../../../src/CORALean/NN/Layers/Theorems/ConvTransposeEncloses.lean), [`Layer.convTranspose`](../../../src/CORALean/NN/Layers/Operations/ConvTranspose.lean) | route b — soundness stated for any `FloatOps 𝕋` and any representation the linear layer is stated for. The layer is `Layer.linear` at the transpose of the stencil of CORA's helper `nnConv2DLayer` (its `aux_conv2Mat`, the filter's channel axes swapped, run from the large output image to the small input image). It encloses the scatter `x ↦ Wᵀ x + b`; the helper's taps arrive as data. `Layer.conv2dTranspose` is the same map at the geometry CORA.cpp stores, the convolution from the output image back to the input, for any stride, dilation, pads, groups and output padding. |
| `nnElementwiseAffineLayer` | float | [`Layer.elementwiseAffine_encloses`](../../../src/CORALean/NN/Layers/Theorems/ElementwiseAffineEncloses.lean), [`Layer.elementwiseAffine`](../../../src/CORALean/NN/Layers/Operations/ElementwiseAffine.lean) | route b — soundness stated for any `FloatOps 𝕋`; `Layer.linear` at the diagonal of the scale; scale and offset are full vectors, CORA's scalar broadcast is the caller's `fun _ => c`. cora-issue — CORA's `nn/layers/linear/nnElementwiseAffineLayer.m` evaluates a `conZonotope` by `c = scale * c + offset; G = scale * G` (l. 150-154) and a `taylm` by `r = scale * input + offset` (l. 136-139), a matrix product, while `evaluatePolyZonotope`, the interval and the batch evaluations use the elementwise `scale(:) .* c` ([`Layer.elementwiseAffineConZonotope_cora_crash`](../../../src/CORALean/NN/Layers/Counterexamples/ElementwiseAffineConZonotopeCora.lean)). Details below. |
| `nnExpLayer` | float | [`Layer.exp_outer`](../../../src/CORALean/NN/Layers/Theorems/ExpSound.lean), [`expRelaxation_enclosesWhere`](../../../src/CORALean/NN/Layers/Theorems/ExpRelaxationEncloses.lean), [`Layer.exp`](../../../src/CORALean/NN/Layers/Operations/Basic.lean) | route b — soundness stated for any `FloatOps 𝕋`, on the sets whose box has its right ends at most `2ᵏ/2`, which is `Float.expUp`'s range (no format bounds `exp` everywhere); the slope-zero monotone relaxation, not CORA's order-1 Singh polynomial; cora-issue — CORA's `nn/layers/nonlinear/nnExpLayer.m` (l. 35-38) declares `function der1 = getDerBounds(obj, l, u)`, one output, while the abstract method of `nnActivationLayer` is `[df_l,df_u] = getDerBounds(obj, l, u)` and `minMaxDiffOrder` calls `[der1l,der1u] = layer.getDerBounds(l, u)` ([`Layer.exp_cora_crash`](../../../src/CORALean/NN/Layers/Counterexamples/ExpGetDerBoundsCora.lean)). Details below. |
| `nnGCNLayer` | float | [`GNN.gcn_exact`](../../../src/CORALean/NN/Graph/Theorems/ConvExact.lean), [`GNN.gcn_exact_of_adjacency`](../../../src/CORALean/NN/Graph/Theorems/ConvExactOfAdjacency.lean) · float: [`GNN.gcn`](../../../src/CORALean/NN/Graph/Operations/FloatGcn.lean), [`GNN.gcn_outer`](../../../src/CORALean/NN/Graph/Theorems/FloatGcnOuter.lean) | route a — `Float.GNN.gcn` on `Float.PolyZonotope` over the node features stacked by `GNN.flatten` (float polynomial zonotopes are vector-shaped): `PolyZonotope.mtimes` at the matrix of `H ↦ H W`, then at that of `H ↦ P H` (`leftMat`, `rightMat`: entries of `P`, `W` and the exact zero, so nothing rounds building them). Outer — every `H` whose stack lies in the input maps by the real `H ↦ P H W` (at the reals the stored floats denote) into the output; the rounding is in the error box |
| `nnGNNGlobalPoolingLayer` | float | [`GNN.sumPool_exact`](../../../src/CORALean/NN/Graph/Theorems/PoolingExact.lean) · float: [`GNN.sumPool`](../../../src/CORALean/NN/Graph/Operations/FloatSumPool.lean), [`GNN.sumPool_outer`](../../../src/CORALean/NN/Graph/Theorems/FloatSumPoolOuter.lean) | route a — `Float.GNN.sumPool`: `PolyZonotope.mtimes` at the 0/1 pooling matrix on the stacked node features (`GNN.flatten`), landing in `Vec 𝕋 F`; outer — the real `sumPoolLin` of every `H` whose stack lies in the input lies in the output. Sum pooling only (the real row has no mean pooling) |
| `nnGNNLayer` | out-of-scope | n/a — matlab-runtime | abstract class constructor |
| `nnGNNLinearLayer` | float | [`GNN.linear`](../../../src/CORALean/NN/Graph/Operations/Linear.lean), [`GNN.linearPolyZonotope`](../../../src/CORALean/NN/Graph/Operations/LinearPolyZonotope.lean), [`GNN.linearPolyZonotope_exact`](../../../src/CORALean/NN/Graph/Theorems/LinearPolyZonotopeExact.lean) · float: [`GNN.linear`](../../../src/CORALean/NN/Graph/Operations/FloatLinear.lean), [`GNN.linear_outer`](../../../src/CORALean/NN/Graph/Theorems/FloatLinearOuter.lean) | route a — `Float.GNN.linear`: `PolyZonotope.mtimes` at the matrix of `H ↦ H Wᵀ` on the stacked node features (`GNN.flatten`), then `PolyZonotope.plus` with the bias point (`biasPoint`); outer — the real `H Wᵀ + 1 bᵀ` of every `H` whose stack lies in the input lies in the output. `H ↦ H Wᵀ + 1 bᵀ` on the node-feature matrix (CORA's reshape of the stacked vector); on a matrix polynomial zonotope the bias goes to the center only, via `PolyZonotope.map` then `shift`, exactly (equality, no approximation). The `evaluateSensitivity` kron form is not separate |
| `nnGNNProjectionLayer` | float | [`GNN.select`](../../../src/CORALean/NN/Graph/Operations/Select.lean), [`GNN.select_mul`](../../../src/CORALean/NN/Graph/Theorems/SelectMul.lean), [`GNN.selectMat`](../../../src/CORALean/NN/Graph/Operations/SelectMat.lean), [`GNN.selectMat_mul`](../../../src/CORALean/NN/Graph/Theorems/Basic.lean) | route b — `GNN.selectMat` is generic over `Scalar 𝕋` with `ExactScalar 𝕋` (it places `1` and `0` only, which every float format holds exactly), computable; `selectMat_mul` is stated for it: at the real values, the product with the node features keeps the selected rows. The projection matrix `eye(numNodes)(nodes_keep,:)` is `GNN.select` at ℝ, `select_mul` its row-selection theorem. |
| `nnGeneratorReductionLayer` | float | [`Layer.generatorReduction_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.generatorReduction`](../../../src/CORALean/NN/Layers/Operations/GeneratorReduction.lean) | route b — stated for any set representation with `Reduce`, which the float zonotope instantiates; the representation's `reduce`, not CORA's Girard-by-length rule |
| `nnGroupSortLayer` | float | [`groupSort`](../../../src/CORALean/NN/Layers/Operations/GroupSort.lean), [`groupSort_perm`](../../../src/CORALean/NN/Layers/Theorems/GroupSortPerm.lean), [`groupSort_sorted`](../../../src/CORALean/NN/Layers/Theorems/GroupSortSorted.lean) · float: [`groupSortFloat`](../../../src/CORALean/NN/Layers/Operations/GroupSortFloat.lean), [`groupSortFloat_perm`](../../../src/CORALean/NN/Layers/Theorems/GroupSortFloatPerm.lean), [`groupSortFloat_sorted`](../../../src/CORALean/NN/Layers/Theorems/GroupSortFloatSorted.lean) | route a — `groupSortFloat` sorts each chunk of `groupSize` entries by the scalar's own comparison `le`; every chunk of the result is a permutation of the input chunk, whatever `le` answers (nothing is rounded, entries only move), and ascending at the real values under the hypothesis that `le` is exact. Nothing about the float comparison is claimed beyond that hypothesis. `evaluateNumeric` only (CORA's zonotope evaluation throws for this layer): chunks of `groupSize`, each sorted ascending; every chunk of the result is a permutation of the input chunk and ascending, for `groupSize > 0`. The `Inf` padding of a short last chunk sorts last and is cut, so is not modelled. Real: the sort uses the classical order of ℝ. |
| `nnIdentityLayer` | float | [`Layer.identity_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.identity`](../../../src/CORALean/NN/Layers/Operations/Basic.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `nnInvSqrtRootLayer` | float | [`invSqrtRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/InvSqrtRelaxationEncloses.lean) · float: [`Layer.invSqrtRoot_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`invSqrtRootRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/InvSqrtRootRelaxationEncloses.lean), [`Layer.invSqrtRoot`](../../../src/CORALean/NN/Layers/Operations/Basic.lean), [`invSqrtRootEnclosure`](../../../src/CORALean/NN/Layers/Operations/InvSqrtRootEnclosure.lean) | route b — soundness stated for any `FloatOps 𝕋`, on every set; the slope-zero antitone relaxation `Relaxation.ofAntitone` at `1/√(max x 1)` from `sqrtUp` and `sqrtDown`, not the real `invSqrtRelaxation` (which takes the smaller error of the range and the derivative bracket) |
| `nnLayer` | float | [`Layer`](../../../src/CORALean/NN/Layers/Layer.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`); cora-issue — CORA's `nn/layers/nnLayer.m` (l. 141-144) evaluates a layer on an interval by `bounds = obj.evaluateNumeric(cat(3,bounds.inf,bounds.sup), options); bounds = interval(bounds(:,:,1),bounds(:,:,2))`: the layer function at the two end points ([`Layer.evaluateInterval_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/EvaluateIntervalCora.lean)). Details below. |
| `nnLeakyReLULayer` | float | [`Layer.leakyRelu_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`leakyReluRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/LeakyReluRelaxationEncloses.lean), [`Layer.leakyRelu`](../../../src/CORALean/NN/Layers/Operations/LeakyRelu.lean) | route b — soundness stated for any `FloatOps 𝕋`, for a stored `α ≤ 1`; the convex line-and-gap relaxation at a clamped slope, as ReLU's |
| `nnLinearLayer` | float | [`Layer.linear_exact`](../../../src/CORALean/NN/Theorems/Real/LinearExact.lean), [`Layer.linear_encloses`](../../../src/CORALean/NN/Layers/Theorems/LinearEncloses.lean), [`Layer.linear`](../../../src/CORALean/NN/Layers/Operations/Linear.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`); cora-issue — CORA's `nn/layers/linear/nnLinearLayer.m` has a property `d`, "approx error (additive)", which `neuralNetwork/computeReducedNetwork.m` (l. 228-246) sets to `W2*approx_error` for the merged neurons of a reduced network ([`Layer.linearConZonotope_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/LinearErrorCora.lean)). Details below. |
| `nnLipConstrLinearLayer` | float | [`Layer.lipConstrLinear`](../../../src/CORALean/NN/Layers/Operations/LipConstrLinear.lean), [`Layer.lipConstrLinear_encloses`](../../../src/CORALean/NN/Layers/Theorems/LipConstrLinearEncloses.lean), [`Layer.lipConstrScale_rowSum_le`](../../../src/CORALean/NN/Layers/Theorems/LipConstrScaleRowSumLe.lean) · float: [`Layer.lipConstrLinearFloat_encloses`](../../../src/CORALean/NN/Layers/Theorems/LipConstrLinearFloatEncloses.lean), [`Layer.lipConstrScaleFloat_mem`](../../../src/CORALean/NN/Layers/Theorems/LipConstrScaleFloatMem.lean), [`Layer.lipConstrLinearFloat`](../../../src/CORALean/NN/Layers/Operations/LipConstrLinearFloat.lean), [`Layer.lipConstrScaleFloat`](../../../src/CORALean/NN/Layers/Operations/LipConstrScaleFloat.lean), [`Layer.lipConstrLinearFold`](../../../src/CORALean/NN/Layers/Operations/LipConstrLinearFold.lean), [`Layer.lipConstrLinearFold_encloses`](../../../src/CORALean/NN/Layers/Theorems/LipConstrLinearFoldEncloses.lean) | route a — `x ↦ N (W x + b)` with `N = diag(1 ./ max(1, λ⁻¹ Σⱼ \|Wᵢⱼ\|))`, as `Layer.linear` at `N W` and `N b`; sound at that map, and every row of `N W` has absolute sum at most `λ`. The float layer brackets the diagonal of `N` (the row sum rounded down and up, then the reciprocal), so `N W` and `N b` are interval matrices and vectors, `mtimes` at an interval matrix then `plus` with the bias box. `Layer.lipConstrLinearFloat_encloses`: for `0 < λ` and every input in the set the real `N (W x + b)` at the weights the floats denote lies in the output set. The `λ`-Lipschitz bound `lipConstrScale_rowSum_le` is the real scaling's, not restated at the enclosure |
| `nnMaxPool2DLayer` | float | [`Layer.maxPool_encloses`](../../../src/CORALean/NN/Layers/Theorems/MaxPoolEncloses.lean), [`Layer.maxPool`](../../../src/CORALean/NN/Layers/Operations/MaxPool.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnReLULayer` | float | [`reluRelaxation`](../../../src/CORALean/NN/Layers/Operations/ReluRelaxation.lean), [`Layer.relu_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReluEncloses.lean), [`reluRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReluRelaxationEncloses.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnReshapeLayer` | float | [`Layer.reshape_exact`](../../../src/CORALean/NN/Layers/Theorems/ReshapeExact.lean), [`Layer.reshape_encloses`](../../../src/CORALean/NN/Layers/Theorems/ReshapeEncloses.lean), [`Layer.reshape`](../../../src/CORALean/NN/Layers/Operations/Reshape.lean) | route b — stated for any set representation, no scalar named; the float layers instantiate it (`Examples/RunnableFloat.lean`) |
| `nnRootLayer` | float | [`rootRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/RootRelaxationEncloses.lean) · float: [`Layer.root_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`rootRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.root`](../../../src/CORALean/NN/Layers/Operations/Basic.lean), [`rootEnclosure`](../../../src/CORALean/NN/Layers/Operations/RootEnclosure.lean) | route b — soundness stated for any `FloatOps 𝕋`, on every set (`Real.sqrt` is `0` below `0`, `sqrtUp`/`sqrtDown` are total, computed by Newton's iteration with fuel `p`); the slope-zero monotone relaxation `Relaxation.ofMonotone`, as at ℝ over `Enclosure.exact Real.sqrt`. cora-issue — CORA's `nn/layers/nonlinear/nnRootLayer.m` (l. 41-47) defines `getDf(i)` as `df_i = @(x) 1 / 2 .* df_i1(x)` from `df_0 = f = sqrt`, so `getDf(1) = sqrt(x)/2`; the derivative of `sqrt` is `1/(2 sqrt(x))` (`nnInvSqrtRootLayer.getDf` has it right) ([`Layer.rootDf_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/RootDfCora.lean)). Details below. |
| `nnSShapeLayer` | float | [`IsSShape`](../../../src/CORALean/NN/Layers/Definitions/IsSShape.lean), [`sShapeDerBounds`](../../../src/CORALean/NN/Layers/Operations/SShapeDerBounds.lean), [`sShapeDerBounds_sound`](../../../src/CORALean/NN/Layers/Theorems/SShapeDerBoundsSound.lean), [`sigmoidDeriv_sShape`](../../../src/CORALean/NN/Layers/Theorems/Real/SigmoidDerivSShape.lean), [`tanhDeriv_sShape`](../../../src/CORALean/NN/Layers/Theorems/Real/TanhDerivSShape.lean) · float: [`sShapeDerBoundsFloat`](../../../src/CORALean/NN/Layers/Operations/SShapeDerBoundsFloat.lean), [`sShapeDerBoundsFloat_sound`](../../../src/CORALean/NN/Layers/Theorems/SShapeDerBoundsFloatSound.lean) | route a — outer: `sShapeDerBoundsFloat` computes the derivative bounds over `[l, u]` from float bounds of the derivative at the three points `l`, `u`, `0`. The least value is the lesser of the two ends, the greatest `df 0` where a certified comparison puts `0` inside or `df` at the nearer end where it certifies a side of `0`, and `df 0` (wider than CORA's three cases) where no comparison is certified. Real side: outer: `getDerBounds` only, the bounds on the derivative over `[l, u]` of an S-shaped activation (even derivative, non-increasing away from `0`), shown for the logistic function and tanh; the `NaN` fallback, `reg_polys` and `computeApproxError` are not modelled |
| `nnSigmoidLayer` | float | [`Layer.sigmoid_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`sigmoidRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/SigmoidRelaxationEncloses.lean), [`sigmoidRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/SigmoidRelaxationEncloses.lean), [`Layer.sigmoid`](../../../src/CORALean/NN/Layers/Operations/Sigmoid.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnSoftPlusLayer` | float | [`Layer.softplus_outer`](../../../src/CORALean/NN/Layers/Theorems/SoftplusSound.lean), [`softplusRelaxation_enclosesWhere`](../../../src/CORALean/NN/Layers/Theorems/SoftplusRelaxationEncloses.lean), [`Layer.softplus`](../../../src/CORALean/NN/Layers/Operations/Softplus.lean) | route b — soundness stated for any `FloatOps 𝕋`, on the boxes `IsSoftplusBox` names (positive sharpness, `expUp` and `logDown` in their ranges); the slope-zero monotone relaxation; cora-issue — CORA's `nn/layers/nonlinear/nnSoftPlusLayer.m` (l. 65-77) clamps the slope by `m = min(tol,max(m,1-tol))`, `tol = 1e-8` ([`Layer.softplusExtreme_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/SoftPlusExtremeCora.lean), [`Layer.softplusDf_cora_counterexample`](../../../src/CORALean/NN/Layers/Counterexamples/SoftPlusDfCora.lean)). Details below. |
| `nnSoftmaxLayer` | float | [`Layer.softmax_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/SoftmaxEncloses.lean), [`Layer.softmax_encloses`](../../../src/CORALean/NN/Layers/Theorems/SoftmaxEncloses.lean), [`Layer.softmax`](../../../src/CORALean/NN/Layers/Operations/Softmax.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnSquareLayer` | float | [`Layer.square_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`squareRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/SquareRelaxationEncloses.lean), [`Layer.square`](../../../src/CORALean/NN/Layers/Operations/Square.lean) | route b — soundness stated for any `FloatOps 𝕋`; the derivative-bracket relaxation with the chord slope, not CORA's polynomial regression |
| `nnTanhLayer` | float | [`Layer.tanh_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`tanhRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/TanhRelaxationEncloses.lean), [`tanhRelaxation_encloses`](../../../src/CORALean/NN/Layers/Theorems/Basic.lean), [`Layer.tanh`](../../../src/CORALean/NN/Layers/Operations/Tanh.lean) | route b — soundness stated for any `FloatOps 𝕋`; the layer runs at `Dyadic` (`Examples/RunnableFloat.lean`) |
| `nnVisualizationLayer` | out-of-scope | n/a — plotting/display |  |

## Details

**`computeApproxPoly` — sigmoid and tanh.** Sigmoid and tanh (tanh by the conjugation
`tanh t = 2σ(2t) - 1`: the coefficients `2·2ⁱ·pᵢ` and the constant `-1` stored rounded up, the gap
to their rounded-down twins evaluated over the larger of `abs l` and `abs u` and added to the
doubled error). ReLU has no polynomial fit here, and the `singh` branch is not lifted. Its real
counterparts `Real.deepZSShape`, `Real.deepZSShape_encloses` and `Real.deepZSShape_cube_not_encloses`
stay at ℝ, as does the fit `Real.polyFit`.

**`computeApproxPoly` — the Singh transformer.** Sound only where `f'` stays above its smaller end
value on the box, as for the sigmoid and tanh. For `nnActLayerFromHandle(@(x) x.^3, [], 1)` on
`[-1, 2]` it returns the line `3x + 2` with `d = 0`, which misses `f(1) = 1` (read from the source,
not run). Formalized with the hypothesis that `f'` rises and then falls
(`Real.deepZSShape_encloses`). The code's relaxation at `x³` is `Real.deepZSShape_cube_not_encloses`.
Reachable from the documented API (`monotonicity` is a caller argument of `nnActLayerFromHandle`,
`'singh'` an option of `neuralNetwork/evaluate`; not with the default `'regression'` or built-in
layers): `x ↦ (x, 3 - x) ↦ (x³, (3 - x)³) ↦ x³ + (3 - x)³` on `[-1, 2]` gets the output `[9, 63]`
and misses the true `6.75` at `x = 3/2` (`NN.evaluateSinghCora_misses_counterexample`, the neuron
step modelled at ℝ; a single neuron's marginal stays sound). Formalized as `Real.deepZSShape`, sound
for a derivative rising and then falling
([`deepZSShape_encloses`](../../../src/CORALean/NN/Layers/Theorems/Real/DeepZSShapeEncloses.lean)).

**`computeApproxPoly` — the default regression.** Default `'regression'`: the fit is `polyFit`
(CORA's default regression, noncomputable) and the error bound is sampled. Soundness holds for any
coefficients and is proved at the sigmoid (tanh by conjugation), not for an arbitrary activation.
At order 1 the float definition is `sigmoidRegressionRelaxation`: the slope is the least-squares slope
through 20 points (`pinv(A) * y` of `leastSquarePolyFunc`), clamped into the derivative
bracket, and the error is the bracket's, so no rounding of the fit can make it unsound. CORA's own error
for the sigmoid and tanh at order 1 is the exact extremum (`computeApproxError` of `nnSigmoidLayer` and
`nnTanhLayer`: `σ - m t` at `l`, `u` and `±2 artanh √(1 - 4m)`, resp. `±artanh √(1 - m)`), which is sound in
exact arithmetic. In floats it fails on narrow boxes around `0`: `m` comes out a rounding error above its
maximum `1/4` (resp. `1`), the square root is imaginary, and `computeApproxPoly` returns complex
coefficients and a complex `d`. See MATLAB run below.
`sigmoidRegressionExactRelaxation` is that error, made sound: the slope is `regressionSlope`, unclamped, and the
stationary points are enclosed in float intervals (`atanhDown`, `atanhUp`, `sqrtDown`, `sqrtUp`), where `σ t - m t`
is bounded by monotonicity; where `m ≤ 0` or `m > 1/4` is certified no stationary point is looked for, which is the
narrow-box case that turns CORA's result complex.

**`computeApproxPoly` — regression, MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `nnSigmoidLayer().computeApproxPoly(-1e-9, 1e-9, 1, 'regression')` returns the coefficients `[0.25+0i, 0.5+0i]` and `d = 2.7e-11i`, and likewise for `[-1e-6, 1e-6]` (`d = 2.8e-17 + 1.1e-15i`): 72 of 20000 random boxes of width `1e-12` to `1e2` near `0` are complex. `nnTanhLayer().computeApproxPoly(-1.6666666666666665e-13, 8.3333333333333328e-13, 1, 'regression')` is complex too (14 of 205 boxes of width `1e-12` to `1e-2` near `0`). Every real result of 40000 boxes bounds `|f - p|` on 2001 points (confirmed: no unsound real result; the failure is the complex number, which a later comparison or `max` takes by its absolute value or real part).

**`computeApproxPoly` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: not run (needs a neural network with a polyZonotope evaluation at the 'singh' setting).

**`evaluateConZonotope` — the star set.** Real-layer (ℝ) star set `(c, G, C, d, l, u)`, the ReLU
layer only (the base class and the other activations throw), proved at the corrected center. The LP
bounds (`bound_approx` false) are not computed.

**`evaluateConZonotope` — float layer.** `Float.StarSet` (now the representation `ContSet/StarSet/`)
stores the star set in `𝕋` with an error box `I_error`, which the ReLU step makes symmetric at the
neuron (`Float.StarSet.step_reluError`, the ReLU being 1-Lipschitz). The bounds of the nominal part
of a neuron are the certified corner-hull sums (`Float.StarSet.rowBounds`, rounded outward, not
CORA's center formula). The triangle's chord row has its slope `u/(u-l)` bracketed with the products
rounded to the weaker side and the cost paid into the right-hand side, added only when `l < 0 < u`
and `u - l > 0` are each certified (else the new factor is only bounded).
`Layer.reluStarFloat_encloses`: the real ReLU image lies in the float result.

**`evaluateConZonotope` — the bounds formula.** The center of the box is `(l_ + u_)/2`, not
`(u_ - l_)/2`: the code is right only where `l_ = 0`, but `conversionConZonoStarSet` returns
`l_ = -1`, `u_ = 1` (and for constrained zonotopes the bounds of the polytope), so the bounds are
the true ones shifted by `sum(G(j,:))`.

**`evaluateConZonotope` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): neuralNetwork({nnReLULayer()}).evaluate(conZonotope(`[0;0]`,`[1;-1]`)) has vertices (-1,0) and (1,0), so the image point (0,1) of alpha=-1 is missing, the result is not the unchanged line the note describes (partly confirmed).

**`evaluateZonotopeBatch` — the cut.** Under `options.nn.interval_center` the first `dn` errors
(`dn = numel(approxErrGenIds)`, at most `options.nn.train.num_approx_err` per layer) become
generators of radius `(eu - el)/2` and the center moves by their midpoint `(el + eu)/2`; the other
errors are meant to stay in the center interval as `[el, eu]`, with no offset (l. 165-180). With
`notdDimsIdx` empty the offset reaches them too, so their interval is `[el, eu] + (el + eu)/2`. For
a crossing ReLU `el = 0` and the interval moves up by `eu/2`. Repaired by taking `notdDimsIdx`
before the cut (`experiments/cora-bugs/nn/patchOffset.m`).

**`evaluateZonotopeBatch` — the example.** `nnLinearLayer([1;1;1],[0;0;3])` then `nnReLULayer()` on
`x ∈ [-1, 1]`, one error as a generator (neuron 1) and an interval center. Neuron 3 is `x + 3`
without error, so it fixes the factor; neuron 2 gets the center interval `[0.25, 0.75]` and no
generator for its error, where `[0, 0.5]` is right. At `x = 0` the image `(0, 0, 3)` is outside.

**`evaluateZonotopeBatch` — in `verify`.** `neuralNetwork/verify` sets `interval_center` when
`num_approx_err` is below the largest layer, and its propagations go through this method. The step
was the unlocated one of the `verify` row: see that row of [neuralNetwork.md](neuralNetwork.md).

**`evaluateZonotopeBatch` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): confirmed
(`experiments/cora-bugs/runs/run19.m`, `CHECKS_ENABLED` false). The example returns the center
intervals `[0.25 0.25; 0.25 0.75; 3 3]`, the generators `[0.5 0.25; 0.5 0; 1 0]`, and
`contains(Z, [0;0;3])` is `0` for the zonotope of the output; with `patchOffset.m` neuron 2's
interval is `[0, 0.5]` and `contains` is `1`.

**`nnActLayerFromHandle` — the cause.** `fzero` needs a sign change (`< 0`). With `> 0` the call has
no root to find (it throws, and the `catch` calls `keyboard`) and where the root exists the branch
is skipped. The slope of a regression line or a chord of a convex `f` lies between `df(l)` and
`df(u)`, so the root exists and is always missed, and `computeApproxError` (`nnActivationLayer.m`,
l. 198) turns the end-point values into a radius `d` that is too small.

**`nnActLayerFromHandle` — the example.** Reached by `nnActLayerFromHandle(@exp, id, 2)` (the third
argument is the documented `n-times monotonic`) and `evaluate` of a zonotope, with `poly_method`
`'bounds'` or `'regression'`. For `exp` on `[-1,1]` the chord slope `m = (e - 1/e)/2` gives `f - p`
the value `cosh 1 = 1.543` at both ends and `0.9855` at the minimum `x = log m`. The regression line
(`1.1146 x + 1.1946`) gives the bounds `[0.2878, 0.4091]` and radius `0.0606`, while the range over
the box is `[-0.2010, 0.4091]` and the radius needed `0.3050`.

**`nnActLayerFromHandle` — the model.** Unsound: the enclosure of the activation, hence the
polynomial zonotope that carries it, misses states. Modelled as `Layer.minMaxDiffOrderCora`, with
`fzero`'s result as a parameter. The theorem shows `x = 0` below the lower bound for the chord of
`exp`, whatever `fzero` returns (run in MATLAB, see Details).

**`nnActLayerFromHandle` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): nnHelper.minMaxDiffOrder(nnActLayerFromHandle(@(x) exp(x),'myexp',2),[m b],-1,1) with the chord of exp on [-1,1] returns [-2e-16,2e-16], the true range of exp(x)-chord is [-0.5576,0] (confirmed).

**`nnConv2DLayer` — the cause.** For an entry with `cl > cu` that is the swap, but for every other
entry `cu` becomes `max(t,t) = t`, the old `cl`, so `[cl,cu]` collapses to the point `cl`.
`max(t,cu)` was meant. A single inverted entry (rounding noise in a propagated bound, or a given
input) in any neuron or batch element repairs the whole batch this way, the layer is then applied to
the collapsed bounds and the upper part of every other center interval is lost.
`neuralNetwork/evaluateZonotopeBatch` is public, and `verify` sets `interval_center` (l. 97, 578, 589) and propagates through `evaluateZonotopeBatch_`. The path is reached only when some `cl > cu`
occurs, which is what the repair is for.

**`nnConv2DLayer` — the example.** With `cl = (0,2)`, `cu = (1,1)` the first interval `[0,1]`
becomes `[0,0]`, the second `[1,2]`. Unsound where the repair runs.

**`nnConv2DLayer` — the model.** Modelled as `Layer.conv2DSanitiseCora`. The theorem shows the entry
`[0,1]` ending below `1` (read from the source, not run).

**`nnConv2DLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: no run: the batch evaluation with options.nn.interval_center was not constructed.

**`nnElementwiseAffineLayer` — the dimension mismatch.** `aux_getScaleAndOffset` returns `scale` as
a column vector (`aux_getPaddedParameter`: `p(:)` for a vector with `numel(p) >= spacDim*out_c`,
`inputSize` unset gives `1`). The constructor accepts column vectors
(`nnElementwiseAffineLayer([2;3],[0;1])`), so for a vector scale of length `n >= 2` and the `n x 1`
center `c` of `conversionConZonoStarSet` the product is `n x 1` times `n x 1` and MATLAB stops with
`Incorrect dimensions for matrix multiplication` (so does `scale * G` unless `G` has `n` rows and
one column). A scalar scale works. `nnBatchNormLayer` inherits both methods and no unit test covers
them. A crash for `evaluate(conZonotope([0;0],eye(2)))`. The `taylm` product is the same expression
(the matrix product of `taylm` was not read).

**`nnElementwiseAffineLayer` — the model.** Modelled as `Layer.elementwiseAffineConZonotopeCora`,
`none` the error. The theorem shows it for `scale = (2,3)` (run in MATLAB, see Details).

**`nnElementwiseAffineLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): neuralNetwork({nnElementwiseAffineLayer(`[2;3]`,`[0;1]`)}).evaluate(conZonotope(`[0;0]`,eye(2))) errors: Incorrect dimensions for matrix multiplication (evaluateConZonotope line 146) (confirmed).

**`nnExpLayer` — the arity.** `nnExpLayer` has no `monotonicity`, so the fast branch is skipped and
the call stops with `Too many output arguments`: `nnExpLayer().evaluate(zonotope(0,1))`
(`computeApproxPoly` with `'regression'` or `'bounds'`, then `computeApproxError`) never returns.
The same for `taylm` and `conZonotope` inputs, and only `'singh'`, which computes `d` itself, avoids
it. There is no unit test for `nnExpLayer`.

**`nnExpLayer` — the model.** Modelled as `Layer.expMinMaxDiffOrderCora`, `none` the error. The
theorem shows it for every `l`, `u` (run in MATLAB, see Details).

**`nnExpLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): neuralNetwork({nnExpLayer()}).evaluate(zonotope(0,1)) errors: Too many output arguments (minMaxDiffOrder line 70) (confirmed).

**`nnLayer` — the cause.** `nnActivationLayer.evaluateInterval` only updates the stored bounds
before calling it, and `nnSquareLayer`, `nnActLayerFromHandle` and `nnSoftmaxLayer` define none (the
overrides are the linear, convolutional, composite and visualization layers), so for every
non-monotone layer the result is not the image. `neuralNetwork/evaluate` with an `interval` input
reaches it (`evaluate_.m`, `aux_evaluateInterval`).

**`nnLayer` — the examples.** `nnSquareLayer` on `interval(-1,2)` gives `[1,4]`, where `x^2` takes
`0` at `x = 0`. `sin` (`instantiateFromString('sin')`) on `interval(0,3)` gives `[0, 0.1411]`, where
the image is `[0, 1]`. Where the end values are in decreasing order (`cos` on `interval(0,4)`) the
`interval` constructor stops with `Lower limit larger than upper limit` (with the checks enabled).

**`nnLayer` — the model.** Unsound. Modelled as `Layer.evaluateIntervalCora`. The theorem is for
`nnSquareLayer` on `[-1,2]` (run in MATLAB, see Details).

**`nnLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): nnSquareLayer cannot be instantiated in this CORA (abstract class), with nnActLayerFromHandle(@(x) sin(x)), evaluate(interval(0,3)) returns [0,0.14112], while sin takes the value 1 on [0,3] (partly confirmed).

**`nnLinearLayer` — the cause.** `evaluateNumeric` samples it (l. 92-95), `evaluateInterval` adds it
(`bounds + obj.d`, l. 111-113) and `evaluatePolyZonotope` adds `center(d)` to `c` and `diag(rad(d))`
to `GI` (l. 134-137). `evaluateTaylm` (`r = obj.W * input + obj.b`) and `evaluateConZonotope`
(`c = obj.W * c + obj.b; G = obj.W * G`) never read it, and neither does `evaluateZonotopeBatch`.
`neuralNetwork/evaluate` accepts `taylm` and `conZonotope` inputs (`evaluate_.m`,
`aux_evaluateConZonotope`), so the reduced network `nn_red` of `computeReducedNetwork` evaluated on
a `conZonotope` or `taylm` returns a set without the error that the other evaluations include
(`nnConv2DLayer` builds its `nnLinearLayer` without `d`, which is right for it).

**`nnLinearLayer` — the example.** `L = nnLinearLayer(1,0); L.d = interval(-1,1)` maps
`interval(0,0)` and `zonotope(0,0)` to `[-1,1]`, `conZonotope(0,0)` to the point `0`, which misses
`1 = 1*0 + 0 + 1`. Unsound for the evaluations of a reduced network.

**`nnLinearLayer` — the model.** Modelled as `Layer.linearConZonotopeCenterCora` and
`Layer.linearConZonotopeGeneratorCora`, one neuron. The theorem shows the output `1` outside CORA's
set (run in MATLAB, see Details).

**`nnLinearLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): nnLinearLayer(1,0) with d=interval(-1,1): evaluate(interval(0,0)) = [-1,1], evaluate(conZonotope(0,0)) has interval hull [0,0] (confirmed).

**`nnRootLayer` — the derivative.** It is stored as `obj.df` and used by `evaluateSensitivity`,
`backpropNumeric`, `getDerBounds`, the Taylor coefficients and `computeApproxPoly`. With
`poly_method = 'singh'` and order 1 (`nnSShapeLayer` sets `monotonicity = 1`, the order defaults to 1) `computeApproxPoly` (l. 75-82) takes `lambda = min(df(l), df(u))`, `mu1`, `mu2 = d` from it.

**`nnRootLayer` — the example.** On `[1/4, 9]` that is `lambda = 1/4` (the true minimal slope is
`1/6` at `9`), `mu1 = 19/32`, `d = 5/32`, and at `x = 4` the gap `2 - (1 + 19/32) = 13/32` exceeds
`d`. Unsound with `'singh'`, a wrong derivative otherwise. Distinct from the row on `'singh'`
([`layers` `computeApproxPoly`](layers.md)) for non-S-shaped `f'`, which is about the transformer.

**`nnRootLayer` — the model.** Modelled as `Layer.rootDfCora` and `Layer.singhOrder1Cora`. The
theorem shows `df(4) = 1`, the derivative `1/4`, and the point `x = 4` outside the band (read from
the source, not run).

**`nnRootLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): nnRootLayer().df(4) = 1 (derivative of sqrt at 4 is 0.25) (confirmed).

**`nnSoftPlusLayer` — the clamp.** Since `max(m,1-tol) >= 1-tol > tol`, `m` is the constant `tol`
for every neuron (the clamp to `[tol, 1-tol]` is `max(tol,min(m,1-tol))`), and the candidate
extremum `xs = (1/k).*log(-m./(m-1))` is `log(tol/(1-tol))/k = -18.4/k`, outside every realistic
box. `aux_imgEncBatch` of `@nnActivationLayer/evaluateZonotopeBatch.m` (candidates `[xs, l]` for
`poly_method = 'bounds'`, the default, and `verif_slope_optim_step_size = 0`, the default) sets the
deviation of a candidate outside the box to `inf` for `el = min(ds)`, so the interior minimum
`x = log(m/(1-m))/k` of `f(x) - m x` is never a candidate.

**`nnSoftPlusLayer` — the example.** With `k = 1` on `[-1,1]`: `m = 1/2`,
`el = eu = f(-1) + 1/2 = 0.8133` and the radius `d = 0`, while `f(0) - 0 = log 2 = 0.6931`. The
neuron's generator then maps the input point `0` to a value outside `m x + [el, eu]`: for the
zonotope `{(t,-t)}` the output point `(f 0, f 0)` is outside CORA's output set
`{(0.8133 + t/2, 0.8133 - t/2)}`. Unsound (the enclosure loses the dependency between neurons).

**`nnSoftPlusLayer` — the sharpness.** CORA's `nn/layers/nonlinear/nnSoftPlusLayer.m` has the
property default `sharpness = 2` and assigns the constructor's value (default `1`) only after
`obj@nnActivationLayer(name)` has run. That constructor stores `obj.df = obj.getDf(1)`, i.e.
`nnHelper.lookupDf`, the symbolic derivative of `obj.f` with `k = obj.sharpness`, which is still
`2`. `lookupDf` keeps it in a persistent map under `layer.layerid`, the class name (`nnLayer.m`, l.
68). So every softplus layer, whatever its sharpness, has the derivative `exp(2x)/(1 + exp(2x))`.
`getDerBounds`, `evaluateSensitivity`, `backpropNumeric` (the training gradient), the Taylor
coefficients and the tangent of `computeApproxPoly` use it. `nnSoftPlusLayer()` (sharpness `1`) gets
`df(1) = 0.881` where the derivative is `exp 1/(1 + exp 1) = 0.731`. A wrong answer, unsound where
the derivative bounds an error.

**`nnSoftPlusLayer` — the model.** Modelled as `Layer.softplusExtremeCora` and
`Layer.softplusErrorLowerCora`. The theorem shows `x = 0` below `el` (read from the source, not
run). Modelled as `Layer.softplusDfCora`, the cached derivative, with the library's `softplus`. The
theorem is the value at `1` for sharpness `1` (read from the source, not run).


**`nnSoftPlusLayer` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: no run: the batch error bound of nnSoftPlusLayer was not constructed.