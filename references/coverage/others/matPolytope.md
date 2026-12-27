# others/@matPolytope

CORA methods of `matrixSet/@matPolytope/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** `VPolytope (Mat ℝ m n)`, the generic `VPolytope` of `ContSet/VPolytope/`; there is no class of its own.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `dim` | out-of-scope | n/a — matlab-runtime | dimension query of the stored array |
| `display` | out-of-scope | n/a — plotting/display |  |
| `expm` | proved | [`MatExp.expmIndPolytope`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpmIndPolytope.lean), [`MatExp.expmIndPolytope_outer`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpmIndPolytopeOuter.lean) | `expm(matP, maxOrder)` is `expmInd(matP, maxOrder)` with the default `maxOrder = 10`, so the call is `expmIndPolytope P 10`; outer for every `maxOrder`: `e^M` of every member is in the polytope. The Minkowski sums keep all vertex sums where CORA's `plus` tries to keep the hull vertices. Real layer only; cora-issue — the Taylor sum is added with `+` (`@matPolytope/plus.m`), whose hull step is wrong when `n·m > h1·h2` (see `plus`: `convhulln` gets the vertices as columns, not rows), so the result is not the sum of the vertices ([`VPolytope.plusPrune_cora_counterexample`](../../../src/CORALean/ContSet/VPolytope/Real/Counterexamples/PlusPruneCora.lean)); |
| `expmInd` | proved | [`MatExp.expmIndPolytope`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpmIndPolytope.lean), [`MatExp.expmIndPolytope_outer`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpmIndPolytopeOuter.lean) | outer for every `maxOrder`: `e^M` of every member is in the polytope; the running product `ePpow * matP` from the identity, the Taylor sum by Minkowski sums, and the vertices of the remainder box of the interval matrix (`exponentialRemainder`) added. The Minkowski sums keep all vertex sums where CORA's `plus` tries to keep the hull vertices. Real layer only; cora-issue — the Taylor sum is added with `+` (`@matPolytope/plus.m`), whose hull step is wrong when `n·m > h1·h2` (see `plus`: `convhulln` gets the vertices as columns, not rows), so the result is not the sum of the vertices ([`VPolytope.plusPrune_cora_counterexample`](../../../src/CORALean/ContSet/VPolytope/Real/Counterexamples/PlusPruneCora.lean)); |
| `expmIndMixed` | — | — | the mixed evaluation is not modelled; cora-issue — CORA's `@matPolytope/simplePlus.m` (l. 31-33) reads `matV1 = summand1.V; [n1,m1,h1] = size(Z1);`, a variable that does not exist (`matV1` was meant; `matPolytope.m` declares the method with the comment `% ?`) ([`MatExp.expmIndMixedPolytope_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Counterexamples/ExpmIndMixedPolytopeCora.lean)). Details below. |
| `getPrintSetInfo` | out-of-scope | n/a — plotting/display |  |
| `intervalMatrix` | float | [`VPolytope.intervalMatrix`](../../../src/CORALean/ContSet/Conversion/Real/Operations/VPolytope_to_Interval.lean), [`VPolytope.intervalMatrix_contains`](../../../src/CORALean/ContSet/Conversion/Real/Theorems/VPolytopeIntervalMatrixContains.lean) · float: [`VPolytope.intervalMatrix`](../../../src/CORALean/ContSet/Conversion/Float/Operations/VPolytope_to_IntervalMatrix.lean), [`VPolytope.intervalMatrix_contains`](../../../src/CORALean/ContSet/Conversion/Float/Theorems/VPolytopeIntervalMatrixContains.lean) | outer: the entrywise minimum and maximum over the vertices, rebuilt from center and radius as CORA does; every member is in the box, which is the smallest box around the vertices. Real layer only; float: outer, the box of the stacked vertices and error (`VPolytope.interval`), unstacked and rebuilt from center and radius |
| `isempty` | out-of-scope | n/a — matlab-runtime | dimension check of the stored array (`any(dim == 0)`), not an emptiness statement about the set |
| `matPolytope` | float | [`VPolytope.toSet`](../../../src/CORALean/ContSet/VPolytope/Real/VPolytope.lean), [`VPolytope.convex_toSet`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/Convex.lean) · float: [`VPolytope`](../../../src/CORALean/ContSet/VPolytope/Float/VPolytope.lean), [`VPolytope.convex_toSet`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/ConvexToSet.lean) | the denotation of the class, the hull of the matrix vertices at `VPolytope (Mat ℝ m n)`, and its convexity; not CORA's argument parsing; float: the denoted set is the nominal hull plus the error box at `Mat 𝕋 m n`, and it is convex |
| `matZonotope` | proved | [`VPolytope.matZonotope`](../../../src/CORALean/ContSet/Conversion/Real/Operations/VPolytope_to_Zonotope.lean), [`VPolytope.matZonotope_contains`](../../../src/CORALean/ContSet/Conversion/Real/Theorems/VPolytopeMatZonotopeContains.lean) | outer, at least one vertex: `zonotope.enclosePoints` of the stacked vertices (its default `'maiga'`), zero generators dropped, reshaped back; the principal-direction oracle `dir` of `'maiga'` (`svd`) is an argument, so the result is CORA's for that oracle. Real layer only |
| `mpower` | float | [`VPolytope.mpower`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Mpower.lean), [`VPolytope.mpower_outer`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/MpowerOuter.lean) · float: [`VPolytope.mpower`](../../../src/CORALean/ContSet/VPolytope/Float/Operations/Mpower.lean), [`VPolytope.mpower_outer`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/MpowerOuter.lean) | outer, square matrices: `M ^ k` of every member is in the `k`-th power, built left to right as CORA does (the identity for `0`, the polytope for `1`, then `((P * P) * P) …`). Real layer only; float: the same left-to-right order with the rounded `VPolytope.matMul` |
| `mtimes` | float | [`VPolytope.matMul`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Basic.lean), [`VPolytope.matMul_outer`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/Basic.lean), [`VPolytope.matMulLeft_exact`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/Basic.lean), [`VPolytope.matMulRight_exact`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/Basic.lean) · float: [`VPolytope.matMul`](../../../src/CORALean/ContSet/VPolytope/Float/Operations/MatMul.lean), [`VPolytope.matMul_outer`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/MatMulOuter.lean) | matrix polytope times matrix polytope is outer (every product of a vertex of each, in the order of `VPolytope.bilin`, not CORA's; the set of products is no polytope); a numeric factor on either side is exact. Real layer only; float: outer, the pairwise vertex products rounded down with the gap and the cross terms of `(a + e)(b + f)` in the error box; a numeric factor is a one-vertex polytope through the same product, with no separate exactness claim |
| `numverts` | out-of-scope | n/a — matlab-runtime | field getter: the size of the stored vertex array |
| `plot` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `@matPolytope/plot.m` has the signature `plot(matP,varargin)` and then sets `matP=varargin{1}` (l. 33, 37, 41), which is the list of dimensions. A crash; no Lean witness, a plot is outside the model (run in MATLAB, see Details) |
| `plus` | float | [`VPolytope.plus`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Plus.lean), [`VPolytope.plus_exact`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/PlusExact.lean) · float: [`VPolytope.matPlus`](../../../src/CORALean/ContSet/VPolytope/Float/Operations/MatPlus.lean), [`VPolytope.matPlus_outer`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/MatPlusOuter.lean) | exact, generic over the ambient type, used at `Mat ℝ m n`: the vertices are all sums, whose hull is the Minkowski sum; Real layer only. float: outer, the stacked pairwise sums rounded down with the gap in the error box; no hull pruning. cora-issue — CORA's `@matPolytope/plus.m` (l. 55-58) calls `K = convhulln(vecVpot, opt)` on `vecVpot`, an `(n·m) × (h1·h2)` array with one vertex per *column*, while `convhulln` takes one point per *row* (every other CORA call passes the transpose: `polytope/constraints.m` l. 219, `priv_compact_V.m` l. 49), and then `vecVpot(K,:)` picks rows, i.e. matrix entries, not vertices ([`VPolytope.plusPrune_cora_counterexample`](../../../src/CORALean/ContSet/VPolytope/Real/Counterexamples/PlusPruneCora.lean)). Details below. |
| `polytope` | float | [`VPolytope.vec`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Basic.lean), [`VPolytope.vec_exact`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/Basic.lean) · float: [`VPolytope.vec`](../../../src/CORALean/ContSet/VPolytope/Float/Operations/Vec.lean), [`VPolytope.vec_exact`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/VecExact.lean) | exact: the vertices stacked column by column (`reshape(·, [], numverts)`) denote the stacked members. Real layer only; float: exact too, entries move and the error box is stacked |
| `representsa` | proved | [`VPolytope.vec`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Basic.lean), [`VPolytope.vec_representsa`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/VecRepresentsa.lean) | `representsa(polytope(matP), type)`: the stacking preserves the set, so the polytope is empty, or a single matrix, exactly when the stacked one is; the other types are not modelled for V-polytopes. Real layer only |
| `simplePlus` | float | [`VPolytope.plus`](../../../src/CORALean/ContSet/VPolytope/Real/Operations/Plus.lean), [`VPolytope.plus_exact`](../../../src/CORALean/ContSet/VPolytope/Real/Theorems/PlusExact.lean) · float: [`VPolytope.matPlus`](../../../src/CORALean/ContSet/VPolytope/Float/Operations/MatPlus.lean), [`VPolytope.matPlus_outer`](../../../src/CORALean/ContSet/VPolytope/Float/Theorems/MatPlusOuter.lean) | exact, as `plus`: all pairwise vertex sums without the hull step; float: outer, as `plus`. cora-issue — CORA's `@matPolytope/simplePlus.m` (l. 31-33) reads `matV1 = summand1.V; [n1,m1,h1] = size(Z1);`, a variable that does not exist (`matV1` was meant; `matPolytope.m` declares the method with the comment `% ?`); The account is that of `expmIndMixed`, in its row ([`MatExp.expmIndMixedPolytope_cora_counterexample`](../../../src/CORALean/ContDynamics/LinearSys/MatExp/Counterexamples/ExpmIndMixedPolytopeCora.lean)) |
| `size` | out-of-scope | n/a — matlab-runtime |  |
| `vertices` | out-of-scope | n/a — matlab-runtime | field getter |

## Details

**`expmIndMixed` — the crash.** `@matPolytope/expmIndMixed.m` (l. 38-43) is its only caller: for
`intermediateOrder >= 1` the first pass of its loop calls `simplePlus(eP, ...)`, and MATLAB stops
with `Unrecognized function or variable 'Z1'`, for every matrix polytope. Only
`intermediateOrder = 0`, which skips the loop, reaches the interval part. (The function also
declares two outputs, `[eP,eI]`, where `priv_mappingMatrix` asks `expmIndMixed(A,...)` for five.) A
crash.

**`expmIndMixed` — the model.** Modelled as `MatExp.simplePlusPolytopeCora` (the error) and
`MatExp.expmIndMixedPolytopeCora`, the loop. The theorem shows `none` for every
`intermediateOrder >= 1` (run in MATLAB, see Details).

**`expmIndMixed` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): expmIndMixed(matPolytope(V),1,3) errors: Unrecognized function or variable 'Z1' (simplePlus line 32) (confirmed).

**`plus` — the pruning.** CORA then prunes to the hull vertices with `convhulln` (and keeps all sums
if that fails), which the formalization does not model (see below).

**`plus` — the failure modes.** For `n·m ≤ h1·h2` `convhulln` has too few points and throws, which
the `try` catches (all sums are kept, correctly). For `n·m > h1·h2` it succeeds and the result is
wrong, or the final `reshape` errors.

**`plus` — the witness.** Witness: `A = [0 1; 1 0]`, `B = [0 1; 0 1]`,
`matPolytope(cat(3,A,B)) + matPolytope(zeros(2,2))` has the vertices `A` and `B`. The points are the
four entry pairs `(0,0), (1,0), (1,1), (0,1)`, the facets are their four edges, and the result is
four matrices, not all on the line through `A` and `B`, in whatever order `convhulln` lists them
(scipy's Qhull, run: `[[1,1],[0,1]]`, `[[0,1],[0,0]]`, `[[0,1],[1,1]]`, `[[0,0],[0,1]]`; MATLAB not
run).

**`plus` — the callers.** `expm` and `expmInd` add with `+` and are affected likewise.

**`plus` — the model.** Modelled as `VPolytope.plusPruneCora`, lines 55-60 on the rows of `vecVpot`.
The theorem covers all 384 orders and orientations of the four edges.

**`plus` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): matPolytope(cat(3,`[0 1;1 0]`,`[0 1;0 1]`))+matPolytope(zeros(2,2)) has 4 vertices, the sum has 2 (confirmed).

**`expm` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): matPolytope(cat(3,`[0 1;1 0]`,`[0 1;0 1]`))+matPolytope(zeros(2,2)) has 4 vertices, the sum has 2 (confirmed).

**`expmInd` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): same plus as the expm row: the sum has 4 vertices instead of 2 (expm itself not run) (confirmed).

**`simplePlus` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): expmIndMixed(matPolytope(V),1,3) errors in simplePlus line 32: Unrecognized function or variable 'Z1' (confirmed).

**`plot` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): plot(matPolytope(V),`[1 2]`) errors: Index exceeds the number of array elements (confirmed).

**`plus` — a summand of another class.** `plus.m` handles a matrix polytope and numbers and has no other branch, so any other summand is ignored without a message, and the result misses the sum. MATLAB R2024b, CORA v2026.1.0 (904a444): matPolytope(V)+intervalMatrix(10*ones(2),ones(2)) returns the vertices of V unchanged (confirmed).
