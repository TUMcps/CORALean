# hybridDynamics/@nonlinearReset

CORA methods of `hybridDynamics/@nonlinearReset/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md).

**CORALean counterpart:** `NonlinearReset`.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `derivatives` | float | [`NonlinearReset.jacobianFloat`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetJacobianFloat.lean), [`NonlinearReset.jacobianFloat_mem`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetJacobianFloatMem.lean) | route a — the boxes hold the Jacobians in the states and inputs. CORA also builds function handles of the higher derivatives. |
| `eq` | out-of-scope | n/a — matlab-runtime |  |
| `evaluate` | float | [`NonlinearReset.evaluate`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetEvaluate.lean), [`NonlinearReset.evaluate_toNonlinearReset`](../../../src/CORALean/HybridDynamics/Theorems/Basic.lean) · float: [`NonlinearReset.FloatModel.evaluateFloat`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetEvaluateFloat.lean), [`NonlinearReset.evaluate_mem_evaluateFloat`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetEvaluateMemEvaluateFloat.lean) | Real side: numeric arguments only, `x_ = f(x, u)`; the set-valued evaluation, a Taylor expansion with a remainder over `J`, `H`, `T`, is not given; the theorem is agreement with `Transition.reset` at a point. cora-issue — CORA's `@nonlinearReset/evaluate.m` bounds the second-order term of every output by the Hessian of output 1, and `aux_expansionPoint` tests `isnumeric(x)` where `isnumeric(u)` is meant, so it stops for a set `x` and a numeric `u`. Formalized as printed (`NonlinearReset.expansionPointCora`, `none` the error, arguments `NonlinearReset.Arg`), with a theorem for a set `x` and a numeric `u` (run in MATLAB, see Details) ([`NonlinearReset.secondOrderBoundCora`](../../../src/CORALean/HybridDynamics/Counterexamples/NonlinearResetSecondOrderBoundCora.lean), [`NonlinearReset.secondOrderBoundCora_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/NonlinearResetSecondOrderBoundCora.lean), [`NonlinearReset.expansionPointCora_crash`](../../../src/CORALean/HybridDynamics/Counterexamples/NonlinearResetExpansionPointCora.lean)). Details below. |
| `isequal` | out-of-scope | n/a — matlab-runtime |  |
| `lift` | float | [`NonlinearReset.lift`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetLift.lean), [`NonlinearReset.lift_evaluate_bind`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetLiftBind.lean), [`NonlinearReset.lift_evaluate_of_not_mem`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetLiftOfNotMem.lean) · float: [`NonlinearReset.FloatModel.lift`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetLiftFloat.lean), [`NonlinearReset.FloatModel.Encloses.lift`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetFloatModelEnclosesLift.lean) | route a — float: `FloatModel.lift` places the old model's box at the bound coordinates (the last write wins) and the box of the coordinate or the origin elsewhere, which rounds nothing; `Encloses.lift` says it encloses the lifted reset for an injective `stateBind`. Real side: `R^n → R^n` only, as in CORA; exact: at the bound coordinates (`stateBind` injective) the lifted reset is the old one applied to the bound state and input, and elsewhere it is the identity if `id` holds and `0` otherwise |
| `ne` | out-of-scope | n/a — matlab-runtime |  |
| `nonlinearReset` | float | [`NonlinearReset`](../../../src/CORALean/HybridDynamics/Definitions/NonlinearReset.lean), [`Transition.toNonlinearReset`](../../../src/CORALean/HybridDynamics/Operations/Basic.lean), [`NonlinearReset.evaluate_toNonlinearReset`](../../../src/CORALean/HybridDynamics/Theorems/Basic.lean) · float: [`NonlinearReset.FloatModel`](../../../src/CORALean/HybridDynamics/Definitions/NonlinearResetFloatModel.lean), [`Transition.toNonlinearResetFloat`](../../../src/CORALean/HybridDynamics/Operations/TransitionToNonlinearResetFloat.lean), [`Transition.toNonlinearResetFloat_encloses`](../../../src/CORALean/HybridDynamics/Theorems/TransitionToNonlinearResetFloatEncloses.lean), [`NonlinearReset.FloatModel.ofDynExpr`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetFloatModelOfDynExpr.lean), [`NonlinearReset.FloatModel.ofDynExpr_encloses`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetFloatModelOfDynExprEncloses.lean) | route a — float: a reset's interval extension is a `FloatModel`; the affine reset of a `Transition` is one (`Transition.toNonlinearResetFloat`, `W X ⊕ w` in directed rounding) and `toNonlinearResetFloat_encloses` says it encloses the real reset over any boxes. Real side: the reset is the function `f(x, u)` itself, the dimensions are type indices and the derivative handles are not stored; the theorem says the affine reset of a `Transition` is one, at every point |
| `resolve` | float | [`NonlinearReset.resolve`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetResolve.lean), [`NonlinearReset.resolve_apply`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetResolveApply.lean) · float: [`NonlinearReset.FloatModel.resolve`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetResolveFloat.lean), [`NonlinearReset.FloatModel.Encloses.resolve`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetFloatModelEnclosesResolve.lean) | `NonlinearReset.resolve` takes the product's input `v` indexed by it, as `linearReset/resolve` does, and `NonlinearReset.resolveCORA` transcribes CORA's numbering. exact: the substituted reset at `v` equals the original reset at every stacked input `w` whose bound entries are the outputs `y_c(x_c, u_c)` (`u_c` the globally bound entries) and whose global entries are those of `v`, provided the outputs do not depend on locally bound inputs (CORA throws otherwise); scalar-free. cora-issue — CORA's `@nonlinearReset/resolve.m` numbers the globally bound inputs `1, 2, ...` in the order they occur and ignores the global index they are bound to, so out-of-order bindings feed the wrong input ([`aux_globalColumns`](../../../src/CORALean/HybridDynamics/Counterexamples/NonlinearResetResolveCORA.lean)). Details below. |
| `synchronize` | float | [`NonlinearReset.synchronize`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetSynchronize.lean) · float: [`NonlinearReset.FloatModel.synchronize`](../../../src/CORALean/HybridDynamics/Operations/NonlinearResetSynchronizeFloat.lean), [`NonlinearReset.FloatModel.Encloses.synchronize`](../../../src/CORALean/HybridDynamics/Theorems/NonlinearResetFloatModelEnclosesSynchronize.lean) | route a — float: `FloatModel.synchronize` sums the component boxes and adds the pre-jump box at `idStates`, each sum rounded outward; `Encloses.synchronize` says it encloses the synchronized reset. Real side: exact: `f = Σ f_i(x, u) + x(idStates)`, definitionally |

## Details

**`evaluate` — float layer.** route a — float: a `FloatModel` (an interval extension of `f` over
boxes of states and inputs, tied to `f` by `Encloses`) evaluated by `evaluateFloat`.
`evaluate_mem_evaluateFloat` says the real value at any point of the boxes lies in the box returned.

**`evaluate` — cora-issue, the Hessian bound.** CORA's `@nonlinearReset/evaluate.m`,
`aux_tensorOrder2` (l. 109-137), builds the Hessian bound by
`arrayfun(@(i) [interval(reshape(Hx.inf(1,:,:),[n+m,n]), ...), ...], 1:2)`: the lambda ignores `i`
and reads output `1` (the first index of `Hx`, `Hu` is the output; `derivatives.m` l. 82 derives the
Jacobian rows), so `secondOrder(i) = 0.5 * dz' * H_ * dz` is the bound of output 1 for every output.
`1:2` is also hard-coded, so a reset with three outputs leaves `secondOrder(3) = 0` and with one
output `secondOrder(2)` grows the vector. The Taylor form `x_ = f(p) + [Jx,Ju]*(z-p) + [-s,s]` needs
the Lagrange remainder of each output with its own Hessian. Witness `f = [x1+u; x2^2]`,
`x = zonotope([0;1], eye(2))`, `u = zonotope(0)`: center `(0,1,0)`, `dz = (1,1,0)`, output 1 has
Hessian `0`, output 2 has `2` at `(x2,x2)`. CORA's output 2 is `1 + 2(x2-1) = [-1,3]` but `x2 = 2`
gives `4`, and the own Hessian gives `s = 1` and `[-2,4]`. The reset is applied at every jump of
`@location/reach.m` (`evaluate(loc.transition(iGuard).reset,Rguard{j},params.U)`), so the jumped set
can miss reachable states.

**`evaluate` — cora-issue, the Hessian bound, continued.** Formalized as the bound of output `i`
over coordinates (`NonlinearReset.secondOrderBound`) and as printed
(`NonlinearReset.secondOrderBoundCora`; the bound is generic over a field), with a counterexample
theorem (run in MATLAB, see Details).

**`evaluate` — cora-issue, the expansion point.** CORA's `@nonlinearReset/evaluate.m`,
`aux_expansionPoint` (l. 82-95), assigns `pu` by
`if isa(u,'contSet') pu = center(u); elseif isnumeric(x) pu = u;`: the second test is on `x`, where
`isnumeric(u)` is meant. For a set `x` and a numeric `u` neither holds, `pu` is never assigned and
MATLAB stops with `Output argument 'pu' ... not assigned`. The default `u = zeros(inputDim,1)` is
numeric (l. 28), so `evaluate(reset, x)` with a set `x` stops every time. The case of two numeric
arguments returns before (l. 33-36), and a numeric `x` with a set `u` is fine. A MATLAB error, not a
wrong value.

**`evaluate` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): evaluate(nonlinearReset(@(x,u) [x(1)+u(1), x(2)^2]),zonotope(`[0;1]`,eye(2)),zonotope(0)) has x2 range [-1,3], x2=2 gives 4 (confirmed).

**`resolve` — cora-issue account.** CORA's `@nonlinearReset/resolve.m` ends with
`f_sym = subs(f_sym, u_sym(idxGlobalInput), u_sym(1:numGlobalInputs))` and
`numGlobalInputs = nnz(idxGlobalInput)`, so the globally bound inputs of the components are numbered
`1, 2, ...` in the order they occur and the global index `inputBinds{i}(j,2)` they are bound to is
ignored. `@linearReset/resolve.m` sums the columns of one global index (`B(:,i) = sum(B(:,idx),2)`)
and `parallelHybridAutomaton` has `length(unique(...))` global inputs. So with two components whose
inputs are bound to the global inputs `2` and `1` the first component receives the first argument of
the resolved reset, and with both bound to global input `1` the resolved reset has two inputs where
the product has one (read from the source, not run). `NonlinearReset.resolve` indexes the input by
the global index. `resolveCORA` transcribes CORA's numbering and the counterexample is stated at two
components, inputs bound to `(1, 0)`, the reset `x'_i = u_i` and the arguments `v i = i`: `resolve`
gives `1` for the first state, `resolveCORA` `0`.

**`resolve` — cora-issue account, continued.** The bug reaches `parallelHybridAutomaton` reach:
`mergeTransitionSets.m` calls `transition/synchronize`, whose reset step
`resolve(reset_sync, flowList, stateBinds, inputBinds)` (`synchronize.m:53`) receives the user's
`pHA.bindsInputs`, and the constructor only checks that the left column lies in `0..numComps`, so
out-of-order global inputs are accepted. `NonlinearReset.synchronizeResolveCORA` models that step
and, for the same example with the resets lifted to the product, the first state after the jump is
`1` for `resolve` of the synchronized reset and `0` for CORA's.
([`NonlinearReset.synchronizeResolveCORA_counterexample`](../../../src/CORALean/HybridDynamics/Counterexamples/NonlinearResetSynchronizeResolveCORA.lean)).

**`resolve` — float layer.** Route a, float: `FloatModel.resolve` reads each stacked input as the
global input's box or the bound component output's interval extension at the boxes of its states and
globally bound inputs. `Encloses.resolve` says it encloses `resolve`, given enclosing extensions of
the product reset and of the outputs.


**`resolve` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): not run: witness not constructed in this pass (needs a reach, DAE, observer or hybrid-automaton setup).

**`isequal`, `eq`, `ne` — CORA.cpp's verdict.** The components are compared as the functions of a nonlinear system:
[`DynExpr.sameFunction_within`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/DynExprSameFunctionWithin.lean), without a tolerance
[`DynExpr.sameFunction_eval`](../../../src/CORALean/ContDynamics/NonlinearSys/Theorems/DynExprSameFunctionEval.lean).
