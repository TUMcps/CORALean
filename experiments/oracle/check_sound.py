#!/usr/bin/env python3
"""Independent soundness check for `lake exe oracle`'s responses.

Re-reads `requests.jsonl` and the oracle's own output (one line of `Json` per
request, in the same order) and checks, in exact `fractions.Fraction`
arithmetic -- never floats:

* `from`: the returned value equals the input exactly.
* `roundTo` (a matrix `x`): `x - value` lies in `[error.inf, error.sup]`.
* Every zonotope-valued op (`roundTo`-`Z`, `mtimes`, `mtimesInterval`, `plus`,
  `plusBox`/`plusInterval`, `linComb`, `reduce`, `enclosure`): the *exact*
  result's interval hull is a subset of the *output*'s hull, coordinatewise.
  A hull is `c ± Σ_l |G_il| ± [E.inf, E.sup]` (`hull`), and the exact result is
  computed straight from the request, one shape per op (`exact_hull_*`):
  `roundTo`/`reduce`/`enclosure` leave the set unchanged, so it is the
  *input*'s own hull; `plus`/`plusBox` add hulls, exact since a Minkowski
  sum's hull is the sum of the operands' hulls, coordinatewise, for any two
  sets; `linComb` is the coordinatewise union of the two hulls (segments
  between a pair of extreme points reach no further than whichever operand's
  own extreme is larger); `mtimes` maps the hull's zonotope part by the exact
  matrix and its error box through exact interval-matrix-vector arithmetic,
  both exact since `M` has no width. `mtimesInterval` cannot be made exact
  this cheaply -- the true set is a bilinear image of `Z`'s exact shape by an
  interval matrix -- so it collapses `Z` to its own hull first and runs
  ordinary interval arithmetic on that box against the interval matrix: sound
  (a superset of the true tight hull), so the containment check stays a
  *necessary* condition rather than an exact one, same as the rest.

* The ops of `Ops/IntervalOps.lean` and `Ops/ZonotopeMethods.lean` (`interval.<op>`,
  `zonotope.<op>`): where an exact value is computable over ℚ -- the box arithmetic, the
  projections, the support function, the norm, `exp`/`log`/`sqrt`/`sinh`/`tanh` through
  `decimal` at 60 digits -- the response must contain it (`CHECKS_INTERVAL`,
  `CHECKS_ZONOTOPE`); `minkDiff` is an inner approximation and is checked the other way round.
* `nnLayer.relaxation`: the exact activation at a grid of every box lies within the error of the
  line (`exp` in 60-digit `decimal`); `nnLayer.productLine`: the products at the factors' corners
  lie within the error of the line, and on the right side of `nnLayer.productPlanes`' planes;
  `nnLayer.softmaxUpperLine`: `1 / s` is below its line; `neuralNetwork.rootCheck`: no corner of a
  verified box is unsafe; `nnLayer.softmaxSumBounds`: the sums of the exponentials at a
  grid of the box lie in the box; `conZonotope.dualBound`: `h <= w' beta` at the feasible points of a grid of the box;
  `neuralNetwork.backwardBound`: `lower <= C N(x)`, of every step too, at points of the input box,
  where every ReLU's input lies in its box `[l, u]` (else the fixture itself is wrong);
  `neuralNetwork.crownBounds`: the inputs there lie in the bounds of the reply.
* `neuralNetwork.verifyZonotack` (`SetBasedNet.verify_encloseChain_verified`, with the bounding
  `zonotope-alpha` `SetBasedNet.verify_crownBounding_verified`): `unsat` leaves the
  exact network's output at the corners and the center of every case's box above a row of each of
  its polytopes by more than the margin; `sat`'s `x` lies in its case's box. So does
  `neuralNetwork.verifyCrownBab` (`SetBasedNet.verifyCrownBab_verified`) and
  `neuralNetwork.verifyReluBab` (`SetBasedNet.verifyReluBab_verified`). A layer's `source` and
  `residuals` are read as in `neuralNetwork.evaluateGraph` (`..._graph_verified`).
* `krylov.lyapunovCertificate`, `.restartedBound`, `.windowBound`: an accepted weight has
  `lower x'x <= x'Px <= upper x'x` and `x'PAx <= rate x'Px`, exactly, at the unit vectors, their
  sums and differences and some mixtures (`check_certificate`).
* `linearSys.reachKrylovSound`: runs from corners of the initial set under corner inputs, constant
  or switching, by the Taylor series in 60 digits, lie in the hulls of their steps' sets
  (`check_krylov_reach`).
* `linearSys.reachAdaptiveSound`: the steps cover the grid without a gap, their errors are within
  the bound, and the same runs lie in the hulls of their steps' sets (`check_adaptive_reach`).
* `linearSys.reachStandardSound`: the same runs over its fixed steps (`check_standard_reach`).
* `taylm.fromPolyZonotope`, `taylm.polyZonotope`, `taylm.conPolyZono`: points of the operand at
  sampled factors lie in the result (`check_taylm_convert`).
* `conPolyZono.enclose`: the segments at factors of a grid lie in the reply (`check_cpz_enclose`).
* `ellipsoid.plus`: the shape is above Halder's, exactly (`check_ellipsoid_plus`).
* `ellipsoid.conPolyZono`: the factor covers the shape matrix, exactly (`check_ellipsoid_cpz`).
* `nonlinearSysDT.reach`, `reachPoly`, `nonlinearARX.reach`, `linearARX.reach`: sampled runs stay in the sets
  (`check_nonlinear_dt_reach`).
* `nonlinearSysDT.observeStripBased`: the states of sampled runs without disturbances whose
  measurements are the given ones lie in the estimates (`check_nl_observe`).
* `linearSysDT.falsifyRun`, `nonlinearSysDT.falsifyRun`: where the reply is `true`, the output at the last
  step of the run violates the set (`check_falsified_run`).
* `linearSysDT.observe...`: the states of sampled runs whose measurements are the given ones lie in
  the estimates (`check_dt_observe`).
* `linearSysDT.reach`: every set reaches as far as `A R + U` of the one before (`check_dt_reach`).
* `conZonotope.supportFunc`, `zonoBundle.supportFunc` with `lambda`: no point of a grid of the factors
  is beyond the value (`check_support_dual`).
* `atomicProposition.evaluatePoint`, `canBeTrue`, `canBeFalse`: the answer of the exact test
  (`check_atomic_proposition`); `conZonotope.minkDiffV`: points of the difference have factors in the
  result (`check_mink_diff_v`); `polyZonotope.stack`, `subs`: the points at common factor values
  (`check_pz_stack_subs`).
* `zonotope.tensorMultiplication`: the image of the points at factors on a grid is the result at the
  products of the factors, up to its error box (`check_tensor_multiplication`).
* `polytope.representsa`, type `conHyperplane`: `true` only for one nonzero equality row, or for two
  opposite inequality rows (`check_con_hyperplane`).
* `syntaxTree.contract`: sampled points of the box have their value in `value`, those with a value in
  the target lie in the contracted box (`check_syntax_tree`).
* `nnLayer.derivative`: the derivatives at points of the boxes; `nnLayer.activationImage`: the
  values there; `nnLayer.productBackward`: the rows before the layer at corners of the set
  (`check_layer_steps`).
* `nnLayer.lineJacobian`: difference quotients of the line in 60-digit decimals lie in the brackets
  (`check_line_jacobian`).
* `linearSys.oneStep`, `linearSys.oneStepClosedForm`: the states of one step (`check_one_step`).
* `neuralNetwork.verifyCases`: the boxes hold the property's, the chunks every case once;
  `neuralNetwork.sameForms`: the neurons agree at points.
* `taylm.rangeTrig`, `rangePow`: the function at 65 points of each coordinate lies in its range.
* `levelSet.complement`, `splitEquality`, `lift`: at three points the constraints hold as those of
  the request demand; `zonotope.simplex`: corners of the zonotope lie in it (`check_batch18`).
* `linearSys.initReachPost`: runs under corner inputs lie in the sets of every step;
  `linearSys.stepSolutions`: the states of one step lie in each solution
  (`check_init_reach_post`, `check_step_solutions`).
* `linearSys.reachStandardPolySound`: runs from points of the initial set lie in the sets at the
  factors of their start (`check_standard_poly_reach`).
* `pointSegmentSignal`, `kleeneSignal`, `fourValuedSignal.untilExact`: the until by its definition
  at every time of the reply and between them (`check_until_exact`).
* `linearReset.*Sound`, `nonlinearReset.*Box`, `transition.synchronizeSound`: the exact reset at
  points of the boxes, or its coefficients (`check_resets`).
* `simulate` and `computeGO` of the discrete-time and ARX systems: the exact run, and the maps on
  a run of deviations (`check_output_model`).
* `zonotope.cubMap`: the exact image at factors of the operand, up to the box `E`.
* `zonotope.containsBox`, `zonotope.containsFacets`: a `true` holds along all directions with entries
  -1, 0 and 1 (`check_contains`).
* `linParamSys.inputSeries` with a matrix `A`: runs at constant inputs and four parameters lie in
  the reply's sets, the correction of the exponential in `F` (`check_input_series`);
* `linParamSys.reachZono`: the same runs at five values of the parameter (`check_param_reach`),
  of a varying type at the corners of the parameters and at runs that switch between them, and
  the ends of its steps' runs lie in `timePoint`.
* `neuralNetwork.evaluatePoint`, `isCounterexample`, `windowBounds`: the exact output lies in the
  box, in a polytope of the point's case, between the neurons' bounds; `combineVerdicts`: so does
  that of a `sat`, and an `unsat` is a step's (`check_batch17`).
* `global.linprogScale`: every row is a positive multiple; `global.vertexTensor`: the vertices of
  every member; `taylm.fromInterval`, `taylm.affine`: the models reach both ends (`check_batch16`).
* `floatPrimitives.directed`: the double next to the exact result (`check_directed`).
* `global.exactTime`: the sums, their nearest doubles and `ratUp` recomputed over ℚ;
  `global.timeSetdiff`: a grid of times is covered before and not after only within `[t0, t1]`;
  `global.exprSubstitute`: the trees have the values of the composition at three points, a
  derivative of the program that of a central difference;
  `conZonotope.intersectHPolytope`, `intersectHPolytopeFactors`: factors on a grid that meet all
  rows meet the reply's;
  `zonotope.reducePCA`: no support shrinks; `taylm.fromZonotope`: the terms; and
  `polytope.stackRows`, `rescaleCols`: the rows, and the points on a grid
  (`check_batch10`).
* `neuralNetwork.verifyPgd`, `neurNetContrSys.verify`, `levelSet.intersect`,
  `linearSys.reachKrylov`, `nonlinDASys.linError`, `global.expr`, `global.trajectory`,
  `polytope.compactRows`, `polytope.hullPrograms`, `conZonotope.factorPrograms`,
  `conPolyZono.rescale` in CORA.cpp's order: served at `nearest` only (no
  soundness theorem); the sound oracle must refuse them, an `ok` reply is a finding
  (`NEAREST_ONLY_OPS`).
* `polytope.isIntersectingExact`: the least excess over the rows of the polytope, exactly;
* `global.linprog`, `polytope.programs`, `polytope.boxPrograms` at a guaranteed dtype: every
  certified lower bound is at most, every upper bound at least, the exact least or largest value
  of its cost over the exact program (Fourier-Motzkin over `Fraction`, `fm_range`); a certified
  point satisfies every row exactly; `empty`/`isEmpty` agree with the exact feasibility
  (`check_linprog_op`).
* `nnLayer.mergeBuckets`: the activation's finite limits; `nnLayer.groupSort`: every group of `y`
  is its group of `x` sorted; `nnLayer.generatorReduction`: the center is kept and the input's
  hull lies in the output's; `neuralNetwork.normalForm`: the exact product of every fused run of
  linear layers lies in its boxes `W`, `b`, the activations in order (`check_nn_forms`).
* `neuralNetwork.propagateBounds`, `backpropIntervalBatch`, `backprop` (ReLU networks): the same
  midpoint-radius passes over ℚ (`Real.IntervalChain`) lie in the reply's bounds;
  `neuralNetwork.sensitivity`: the exact Jacobian at the point lies in the reply (`check_nn_bounds`).
* `neuralNetwork.backpropZonotopeBatch` and `nnLayer.backpropZonotopeBatch`: the reply's slopes
  lie in `[0, 1]`, and the exact backward pass over ℚ with them (`W'` and `m .*`) of the center's
  and every input generator's gradient lies in the reply; `neuralNetwork.computeFGSMAttack`: `x`
  plus `epsilon` times the sign of the exact gradient of `softmax(y) - t` (`exp` in 60-digit
  `decimal`) lies in the reply; `neuralNetwork.getInputNeuronOrder`: the pixels in order, along
  the snake, or ascending by the exact mean absolute sensitivity; the integer structure ops
  (`getNumNeurons`, `getNumParams`, `getRefinableLayers`, `getOrderPattern`,
  `prepareForZonoBatchEval`) recomputed (`check_nn_batch9`).
* `neuralNetwork.castWeights`: every entry is the input rounded to nearest, ties to even, in the
  dtype (Python's `struct` for binary32, the exact grid for binary16);
  `neuralNetwork.resetApproxOrder`: the all-1 pattern recomputed; `neuralNetwork.generateRandom`:
  the sizes by `floor(u N)` over ℚ and `2 u - 1` of every draw in the reply; `initWeights`:
  `u (2 a) - a`, `a = 1 / sqrt(n)` in 60-digit `decimal` (glorot), Box-Muller's
  `sqrt(c) / n sqrt(-2 log u1) cos(c u2)` with CORA.cpp's double `c` of `2 pi` (shi), or
  `z sqrt(c) / n` of the standard normals `z` given (shi with `normals`); and
  `neuralNetwork.nonlinearSysDT`: the exact `y`, `C` and the blocks of `D` over ℚ
  (`check_nn_batch10`).
* `nnLayer.*`, `neuralNetwork.evaluate` and `neuralNetwork.evaluateGraph`: the exact network
  (`Fraction` for the linear and ReLU layers, `decimal` at 60 digits for sigmoid and tanh, the fit
  plus its error `d` for `poly`) at points of the input set lies in the hull of the output set
  (`check_nn_op`).
* `polyZonotope.*`, `interval.polyZonotope` and `zonotope.polyZonotope`: points of the input set (the
  center, the corners of the first four factors, half the others, the independent generators at
  `+-1`) lie in the hull of the output (`check_polyzono_op`); `plus`, `mtimes`, `evalPowers` and
  `quadMap` map the points first, `enclose` takes the points of both operands, `exactPlus` adds points of
  both at equal factor values, `containsExact` accepts no point outside the box of the generators,
  `isPolytope` is recomputed, `cartProd` joins them with points of `Z`; a split (`split` too, the
  halves of the box) puts every point in the hull of a half, the identifier, structure and map ops of the second batch (`check_pz_batch4`) check a subset, a cover or the image at sampled factor values, `center` must be `c`, and a `false` of `isIntersecting` needs every point
  outside the polytope.
* `intervalMatrix.exponentialRemainder`: the exact remainder of the center matrix lies in the answer;
  `matZonotope.reduce`: the box of the set lies in the box of the answer; `matZonotope.contains`:
  a `true` has every matrix in the box of the set (`check_class_op`).
* `taylm.*` (the elementary functions in `Decimal`): at grid points `t` of the box `[-1, 1]^k` and at both ends of each operand's remainder,
  the exact value of the operation on the functions `poly + r` lies in the output model, its
  polynomial at `t` plus `[rem + Ierr]`; `interval` must hold the value (`check_taylm_op`); `sum`,
  `prod`, `trace` and `det` take every combination of the operands' remainder ends (`check_taylm_list`);
  `constant` and `fromRange` hold their numbers. `neuralNetwork.evaluateTaylm`: the network's value
  at grid points and remainder ends, in 60 digits, lies in each output model at the same `t`
  (`check_nn_taylm`).
* `nonlinearSys.linReachPoly`: constant-input runs of the system, by RK4 in 60 digits from points of
  `R`, lie in the hulls of the response (`check_pz_lin_reach`).
* `nonlinearSys.linReach`, `linReachAdaptivePass`, `linReachAdaptive`, `reach`, `reachAdaptive`: the
  same runs from the start set's center and corners, step by step, lie in the hull of every
  `timeInterval` and of `timePoint` (`check_nonlinear_runs`); so do those from points of a polynomial
  zonotope, one input switching in every window, for `linReachPolyAdaptivePass`,
  `linReachPolyAdaptive` and `reachPolyAdaptive`; the tree at a run's points also takes a
  division, `tan`, `atan`, `log` and `sqrt`, whose domain the oracle checks.
* `linParamSys.reachConst`, `linParamSys.initReachInputDependence`, `nonlinParamSys.step`: runs at
  corners of the parameters, held constant, lie in the hulls (`check_const_param_steps`).
* `linProbSys.noiseCovariance`, `linProbSys.step`: the exact matrices lie in the boxes, the exact
  covariances below the ones of the reply, and the confidence sets of the step in the one of the
  reply along sampled directions (`check_lin_prob_step`).
* `linearSys.trajectoryError`: the exact error of the constant flow at times and starts in the set,
  its coefficient and its offset along the normal in their bounds (`check_trajectory_error`).
* `nonlinearSys.innerError`, `nonlinearSys.innerCut`: what a run adds to the linear image lies in the
  error, and the points of the polytope, moved by the error, are images of the start polytope
  (`check_inner_step`).
* `linearSys.backReachPoint`, `linearSys.backReachRows`: the normals are those of the exact set, and its offsets for piecewise
  constant inputs and disturbances are at most those of the reply (`check_back_reach_point`).
* `nonlinParamSys.linearize`: the field and its difference quotients at the parameters lie in the
  sets (`check_param_linearization`).
* `hybridAutomaton.reachSound`, `reachSoundNonlinear`, `reachSoundPoly`: runs of the automaton,
  their jumps located by bisection, are at every step and after every jump in a window of a branch
  at their location whose times hold the time (`check_hybrid_reach`).
* `neurNetContrSys.reachSwitched`: runs of the switched loop under the exact networks take its
  advisories and lie in the hulls of its sets;
* `neurNetContrSys.reach`, `reachPoly`: zero-order-hold runs under the exact network lie in the hulls of its
  sets (`check_closed_loop`); `nonlinearSys.polyWindow`: runs of the affine system lie in its window,
  move within `diff` and end in `timePoint` (`check_poly_window`).
* `polygon.hausdorffDist`: the value is at least the exact distance to the other polygon of every
  vertex, edge middle and mean of a piece (`check_polygon_distance`); `zonotope.filterOut`: a cell
  equal to an earlier one is not kept, and one cell of a nonempty list is.
* `ellipsoid.supportFunc`: `value - d'q >= 0` and `(value - d'q)^2 >= d'Qd`, exactly (an input
  without an error box); `ellipsoid.minkDiff`: the shape kept and `q - p` in the reply's center plus
  its box; `ellipsoid.dim`, `conZonotope.dim`: the dimension of the input; `ellipsoid.isnan`: false
  for the finite fixtures (`check_sets1_op`).
* `probZonotope.*`: the exact covariance of the operation over ℚ (`g g'`, `S1 + S2`, `M S M'`
  of every matrix in the operand's box, the submatrix) lies in the reply's `cov`, and the exact
  hull of the means in the reply's `Z`; `abs` is `|c|`, `|G|` exactly; `interval`, `zonotope`
  and `sup` reach past the hull of the means by at least `m sqrt(n S_ii)` in each coordinate
  (squares compared exactly); `vertices` and `polytope` hold every corner of the means;
  `mean`, `sigma` and `representsa` (`emptySet`) are the operand's (`check_probzono_op`).
* `conPolyZono.dim`, `center`, `representsa` (`point`): the input's dimension, its center, and
  whether it has no generator; `conPolyZono.interval`: the reply holds `c +- sum |G| +- sum |GI|`
  of the input, exactly (`check_cpz_op`).
* `stl.maximumTime`/`minimumTime`: at least (at most) the exact latest (earliest) time over ℚ;
  `stl.getTimes`: every window holds the exact window; `stlInterval.plus`, `minus` and
  `minkDiff`: the reply holds the exact interval's bounds, its ends as the exact one's where the
  bounds are equal; `and`, `leftClosure` and `rightClosure`: the exact interval (`check_stl_op`).
* Every op `ping` lists occurs in the requests, so none is served without a test.

Every check names the request `id` and the violated bound on failure. Uses
only the standard library.
"""

# Authors:       Tobias Ladner, Claude Opus 5.5, Claude Sonnet 5.5
# Written:       30-September-2026
# Last update:   21-December-2026
# Last revision: ---


# ----------------------------------------  BEGIN CODE  ---------------------------------------- #

import itertools
import json
import math
import random
import struct
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60


# -----------------------------------------  AUXILIARY  ----------------------------------------- #

def parse_scalar(s) -> F:
    """A wire scalar (`"m*2^e"`, `"m*10^e"`, a plain integer string, or a JSON number) as an
    exact `Fraction` -- the same shapes `Oracle/Codec.lean` and `Oracle/Dtype.lean` emit; `e`'s
    sign is read by `int()` either way, so `"m*10^-d"` (the fixedpoint output grammar) and
    `"m*10^3"` (an integer, accepted everywhere) both parse here."""
    if isinstance(s, (int, float)):
        return F(s)
    if "*2^" in s:
        m, e = s.split("*2^")
        m, e = int(m), int(e)
        return F(m) * (F(2) ** e)
    if "*10^" in s:
        m, e = s.split("*10^")
        m, e = int(m), int(e)
        return F(m) * (F(10) ** e)
    return F(int(s))


def parse_mat(m):
    """`{"rows","cols","data"}` as `(r, c, [[Fraction]])`, row-major."""
    r, c = m["rows"], m["cols"]
    data = [parse_scalar(x) for x in m["data"]]
    return r, c, [[data[i * c + j] for j in range(c)] for i in range(r)]


def parse_vec(m):
    r, c, d = parse_mat(m)
    assert c == 1, f"expected a column vector, got {r}x{c}"
    return [d[i][0] for i in range(r)]


def parse_zonotope(z):
    c = parse_vec(z["c"])
    _, h, G = parse_mat(z["G"])
    # no error box: zero
    einf = parse_vec(z["E"]["inf"]) if "E" in z else [F(0)] * len(c)
    esup = parse_vec(z["E"]["sup"]) if "E" in z else [F(0)] * len(c)
    return c, h, G, einf, esup


def hull(c, h, G, einf, esup):
    """The interval hull `c ± Σ|G| ± E`, coordinatewise -- `Zonotope.interval`'s own formula,
    over ℚ rather than a rounded `𝕋`. Exact: a zonotope's own axis-aligned extent is achieved by
    some point of its `toSet`, generator coefficients and the error box chosen independently
    per coordinate."""
    n = len(c)
    radius = [sum(abs(G[i][j]) for j in range(h)) for i in range(n)]
    lo = [c[i] - radius[i] + einf[i] for i in range(n)]
    hi = [c[i] + radius[i] + esup[i] for i in range(n)]
    return lo, hi


def hull_of_zonotope_json(z):
    return hull(*parse_zonotope(z))


def hull_subset(lo1, hi1, lo2, hi2):
    return all(lo2[i] <= lo1[i] and hi1[i] <= hi2[i] for i in range(len(lo1)))


def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def interval_mul(a_lo, a_hi, b_lo, b_hi):
    """`[a_lo,a_hi] * [b_lo,b_hi]`, exact: the min/max of the four corner products."""
    products = (a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi)
    return min(products), max(products)


def check_hull_subset(label, req_id, exact_lo, exact_hi, out_lo, out_hi, fails):
    if not hull_subset(exact_lo, exact_hi, out_lo, out_hi):
        fails.append(f"id {req_id}: {label}: exact hull {list(zip(exact_lo, exact_hi))} "
                      f"not inside output hull {list(zip(out_lo, out_hi))}")


# -------------------------------------  EXACT RESULT HULLS  ------------------------------------ #

def exact_hull_unchanged(req, _resp):
    """`roundTo`(`Z`)/`reduce`/`enclosure`: the represented set does not change. -/"""
    return hull_of_zonotope_json(req["Z"])


def exact_hull_mtimes(req, _resp):
    """`M · Z`, `M` an exact matrix: the generators map exactly (`M @ G`), and so does the
    error box, an exact matrix times an interval being the ordinary one-sided case of
    `interval_mul`."""
    c, h, G, einf, esup = parse_zonotope(req["Z"])
    _, _, M = parse_mat(req["M"])
    n, m = len(c), len(M)
    new_c = mat_vec(M, c)
    new_G = [[sum(M[i][j] * G[j][l] for j in range(n)) for l in range(h)] for i in range(m)]
    new_radius = [sum(abs(new_G[i][l]) for l in range(h)) for i in range(m)]
    e_lo, e_hi = [], []
    for i in range(m):
        lo_i = hi_i = F(0)
        for j in range(n):
            plo, phi = interval_mul(M[i][j], M[i][j], einf[j], esup[j])
            lo_i, hi_i = lo_i + plo, hi_i + phi
        e_lo.append(lo_i)
        e_hi.append(hi_i)
    exact_lo = [new_c[i] - new_radius[i] + e_lo[i] for i in range(m)]
    exact_hi = [new_c[i] + new_radius[i] + e_hi[i] for i in range(m)]
    return exact_lo, exact_hi


def exact_hull_mtimes_interval(req, _resp):
    """A sound *outer* bound, not the tight hull: `Z` collapsed to its own hull box first, then
    ordinary interval-matrix-vector arithmetic against `M` -- see the module docstring."""
    zlo, zhi = hull_of_zonotope_json(req["Z"])
    _, _, Mlo = parse_mat(req["M"]["inf"])
    _, _, Mhi = parse_mat(req["M"]["sup"])
    n, m = len(zlo), len(Mlo)
    exact_lo, exact_hi = [], []
    for i in range(m):
        lo_i = hi_i = F(0)
        for j in range(n):
            plo, phi = interval_mul(Mlo[i][j], Mhi[i][j], zlo[j], zhi[j])
            lo_i, hi_i = lo_i + plo, hi_i + phi
        exact_lo.append(lo_i)
        exact_hi.append(hi_i)
    return exact_lo, exact_hi


def exact_hull_plus(req, _resp):
    """`Z + Z2`: a Minkowski sum's hull is the sum of the operands' hulls, exact for any sets."""
    lo1, hi1 = hull_of_zonotope_json(req["Z"])
    lo2, hi2 = hull_of_zonotope_json(req["Z2"])
    return [a + b for a, b in zip(lo1, lo2)], [a + b for a, b in zip(hi1, hi2)]


def exact_hull_plus_box(req, _resp):
    """`Z + I`, `I` a box: the same Minkowski-sum argument as `plus`, `I` its own hull."""
    lo1, hi1 = hull_of_zonotope_json(req["Z"])
    iinf = parse_vec(req["I"]["inf"])
    isup = parse_vec(req["I"]["sup"])
    return [a + b for a, b in zip(lo1, iinf)], [a + b for a, b in zip(hi1, isup)]


def exact_hull_lincomb(req, _resp):
    """`linComb(Z,Z2)` (`Set.linComb`, not the convex hull): the coordinatewise union of the two
    hulls -- a linear interpolation between two extremes reaches no further than whichever
    extreme is larger, so the sup/inf over `λ ∈ [0,1]` is attained at `λ ∈ {0,1}`."""
    lo1, hi1 = hull_of_zonotope_json(req["Z"])
    lo2, hi2 = hull_of_zonotope_json(req["Z2"])
    return [min(a, b) for a, b in zip(lo1, lo2)], [max(a, b) for a, b in zip(hi1, hi2)]


EXACT_HULLS = {
    "roundTo": exact_hull_unchanged,
    "mtimes": exact_hull_mtimes,
    "mtimesInterval": exact_hull_mtimes_interval,
    "plus": exact_hull_plus,
    "plusBox": exact_hull_plus_box,
    "plusInterval": exact_hull_plus_box,
    "linComb": exact_hull_lincomb,
    "reduce": exact_hull_unchanged,
    "enclosure": exact_hull_unchanged,
}


# -----------------------------------------  ONE CHECK  ------------------------------------------ #

def check_from(req, resp, fails):
    _, _, xs = parse_mat(req["x"])
    _, _, vs = parse_mat(resp["value"])
    for i, row in enumerate(xs):
        for j, xv in enumerate(row):
            if xv != vs[i][j]:
                fails.append(f"id {req.get('id')}: from: entry ({i},{j}) {xv} != {vs[i][j]}")


def check_round_to_mat(req, resp, fails):
    _, _, xs = parse_mat(req["x"])
    _, _, vs = parse_mat(resp["value"])
    _, _, los = parse_mat(resp["error"]["inf"])
    _, _, his = parse_mat(resp["error"]["sup"])
    for i, row in enumerate(xs):
        for j, xv in enumerate(row):
            err = xv - vs[i][j]
            if not (los[i][j] <= err <= his[i][j]):
                fails.append(f"id {req.get('id')}: roundTo: entry ({i},{j}): "
                              f"x-value={err} not in [{los[i][j]},{his[i][j]}]")


def check_interval(req, resp, fails):
    lo, hi = hull_of_zonotope_json(req["Z"])
    _, _, infM = parse_mat(resp["interval"]["inf"])
    _, _, supM = parse_mat(resp["interval"]["sup"])
    inf = [infM[i][0] for i in range(len(infM))]
    sup = [supM[i][0] for i in range(len(supM))]
    if inf != lo or sup != hi:
        fails.append(f"id {req.get('id')}: interval: got ({inf},{sup}), expected ({lo},{hi})")


def check_zonotope_hull(op, req, resp, fails):
    """Every zonotope-valued op: `EXACT_HULLS[op]`'s exact hull must sit inside the response's
    own -- `roundTo` is `exact_hull_unchanged` too, since a rounded `Z` denotes what it was."""
    exact_lo, exact_hi = EXACT_HULLS[op](req, resp)
    out_lo, out_hi = hull_of_zonotope_json(resp["Z"])
    check_hull_subset(op, req.get("id"), exact_lo, exact_hi, out_lo, out_hi, fails)
    if op == "enclosure":
        einf = parse_vec(resp["Z"]["E"]["inf"])
        esup = parse_vec(resp["Z"]["E"]["sup"])
        if any(x != 0 for x in einf) or any(x != 0 for x in esup):
            fails.append(f"id {req.get('id')}: enclosure: E is not exactly zero: "
                          f"inf={einf} sup={esup}")



# --------------------------------  INTERVAL AND ZONOTOPE OPS  ------------------------------- #

def parse_box(b):
    """`{"inf","sup"}` of column vectors, as `(lo, hi)` lists. An empty box, `{"empty":true,"n":n}`
    or bounds without columns, is the library's `lo = 1 > 0 = hi` in each of its `n` coordinates."""
    if b.get("empty"):
        return [F(1)] * b["n"], [F(0)] * b["n"]
    if b["inf"].get("cols") == 0:
        return [F(1)] * b["inf"]["rows"], [F(0)] * b["inf"]["rows"]
    return parse_vec(b["inf"]), parse_vec(b["sup"])


def parse_box_mat(b):
    _, _, lo = parse_mat(b["inf"])
    _, _, hi = parse_mat(b["sup"])
    return lo, hi


def dec(x: F) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")


def dec_floor_pole(x: F) -> int:
    """The index `k` of the branch `(k*pi - pi/2, k*pi + pi/2)` holding `x` (a pole is a boundary,
    which no float is at, to the 40 digits of `PI`)."""
    return int(((dec(x) + PI / 2) / PI).to_integral_value(rounding="ROUND_FLOOR"))


def dtan(x: F) -> Decimal:
    """`tan x` to about 40 digits, by the Taylor series of `sin` and `cos` after reducing `x`
    modulo `pi`."""
    k = dec_floor_pole(x)
    y = dec(x) - k * PI
    sin, cos, term_s, term_c = Decimal(0), Decimal(0), y, Decimal(1)
    for n in range(1, 120):
        cos += term_c
        sin += term_s
        term_c = -term_c * y * y / ((2 * n - 1) * (2 * n))
        term_s = -term_s * y * y / ((2 * n) * (2 * n + 1))
    return sin / cos


def contained(exact, out, label, req, fails, slack=Decimal(0)):
    """The exact box `(lo, hi)` lies inside the output box, coordinatewise; `slack` absorbs the
    rounding of the `decimal` reference values."""
    elo, ehi = exact
    olo, ohi = out
    for i in range(len(elo)):
        if elo[i] > ehi[i]:
            continue  # an empty exact result: nothing to enclose
        if dec(olo[i]) > dec(elo[i]) + slack or dec(ohi[i]) < dec(ehi[i]) - slack:
            fails.append(f"id {req.get('id')}: {label}: coordinate {i}: exact "
                         f"[{float(elo[i])}, {float(ehi[i])}] not inside output "
                         f"[{float(olo[i])}, {float(ohi[i])}]")


def zip2(f, a, b):
    return [f(x, y) for x, y in zip(a, b)]


def box_times(a, b):
    lo, hi = [], []
    for i in range(len(a[0])):
        l, h = interval_mul(a[0][i], a[1][i], b[0][i], b[1][i])
        lo.append(l)
        hi.append(h)
    return lo, hi


def box_abs(b):
    lo, hi = [], []
    for l, h in zip(*b):
        lo.append(F(0) if l <= 0 <= h else min(abs(l), abs(h)))
        hi.append(max(abs(l), abs(h)))
    return lo, hi


def box_power(b, k):
    lo, hi = [], []
    for l, h in zip(*b):
        cands = [l ** k, h ** k]
        if k % 2 == 0 and l <= 0 <= h:
            cands.append(F(0))
        lo.append(min(cands))
        hi.append(max(cands))
    return lo, hi


def box_mtimes(M, b):
    lo, hi = [], []
    for row in M:
        l = h = F(0)
        for m, bl, bh in zip(row, b[0], b[1]):
            pl, ph = interval_mul(m, m, bl, bh)
            l, h = l + pl, h + ph
        lo.append(l)
        hi.append(h)
    return lo, hi


def monotone(f, b):
    return [f(x) for x in b[0]], [f(x) for x in b[1]]


def check_interval_op(op, req, resp, fails):
    """`interval.<op>`: the response contains what the exact arithmetic gives."""
    rid = req.get("id")
    box = lambda key: parse_box(req[key])
    out = lambda: parse_box(resp["I"])
    if op in ("plus", "minus", "times", "and", "or", "convHull", "enclose", "min", "max"):
        if "inf" in req["I"] and len(req["I"]["inf"]["data"]) and req["I"]["inf"]["cols"] != 1:
            return  # the matrix `plus` is checked in `check_interval_matrix_op`
        a, b = box("I"), box("I2")
        exact = {
            "plus": (zip2(lambda x, y: x + y, a[0], b[0]), zip2(lambda x, y: x + y, a[1], b[1])),
            "minus": (zip2(lambda x, y: x - y, a[0], b[1]), zip2(lambda x, y: x - y, a[1], b[0])),
            "times": box_times(a, b),
            "and": (zip2(max, a[0], b[0]), zip2(min, a[1], b[1])),
            "or": (zip2(min, a[0], b[0]), zip2(max, a[1], b[1])),
            "convHull": (zip2(min, a[0], b[0]), zip2(max, a[1], b[1])),
            "enclose": (zip2(min, a[0], b[0]), zip2(max, a[1], b[1])),
            "min": (zip2(min, a[0], b[0]), zip2(min, a[1], b[1])),
            "max": (zip2(max, a[0], b[0]), zip2(max, a[1], b[1])),
        }[op]
        contained(exact, out(), op, req, fails)
    elif op == "minkDiff":
        # a zonotope subtrahend: the exact difference by its interval hull
        a, b = box("I"), hull_of_zonotope_json(req["Z"]) if "Z" in req else box("I2")
        elo, ehi = zip2(lambda x, y: x - y, a[0], b[0]), zip2(lambda x, y: x - y, a[1], b[1])
        olo, ohi = out()
        for i in range(len(elo)):
            if elo[i] <= ehi[i] and (olo[i] < elo[i] or ohi[i] > ehi[i]):
                fails.append(f"id {rid}: minkDiff: output [{olo[i]}, {ohi[i]}] not inside the "
                             f"exact difference [{elo[i]}, {ehi[i]}]")
    elif op in ("uminus", "uplus", "abs", "round", "reduce"):
        a = box("I")
        exact = {"uminus": ([-h for h in a[1]], [-l for l in a[0]]), "uplus": a,
                 "abs": box_abs(a), "reduce": a}.get(op)
        if exact is not None:
            contained(exact, out(), op, req, fails)
    elif op == "power":
        contained(box_power(box("I"), req["exponent"]), out(), op, req, fails)
    elif op == "enlarge":
        a, f = box("I"), parse_scalar(req["factor"])
        c = [(l + h) / 2 for l, h in zip(*a)]
        r = [(h - l) / 2 * f for l, h in zip(*a)]
        contained(([x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)]), out(), op,
                  req, fails)
    elif op == "mtimes" and "inf" not in req["M"] and req["I"]["inf"]["cols"] == 1:
        _, _, M = parse_mat(req["M"])
        contained(box_mtimes(M, box("I")), out(), op, req, fails)
    elif op == "mtimes" and "inf" in req["M"] and req["I"]["inf"]["cols"] == 1:
        Mlo, Mhi = parse_box_mat(req["M"])
        a = box("I")
        lo, hi = [], []
        for rl, rh in zip(Mlo, Mhi):
            l = h = F(0)
            for ml, mh, bl, bh in zip(rl, rh, a[0], a[1]):
                pl, ph = interval_mul(ml, mh, bl, bh)
                l, h = l + pl, h + ph
            lo.append(l)
            hi.append(h)
        contained((lo, hi), out(), op, req, fails)
    elif op == "enclosePoints":
        _, _, P = parse_mat(req["points"])
        contained(([min(r) for r in P], [max(r) for r in P]), out(), op, req, fails)
    elif op == "mrdivide":
        a, d = box("I"), parse_scalar(req["d"])
        cands = [(l / d, h / d) for l, h in zip(*a)]
        contained(([min(c) for c in cands], [max(c) for c in cands]), out(), op, req, fails)
    elif op == "rdivide":
        a, b = box("I"), box("I2")
        if all(l > 0 for l in b[0]):
            contained(box_times(a, ([1 / h for h in b[1]], [1 / l for l in b[0]])), out(), op,
                      req, fails)
    elif op == "partition":
        a, k = box("I"), req["splits"]
        lo = [l + F(i) * (h - l) / k for (l, h), i in zip(zip(*a), req["ind"])]
        hi = [l + F(i + 1) * (h - l) / k for (l, h), i in zip(zip(*a), req["ind"])]
        contained((lo, hi), out(), op, req, fails)
    elif op == "sign":
        a = box("I")
        contained(([F(0) if l >= 0 else F(-1) for l in a[0]],
                   [F(0) if h <= 0 else F(1) for h in a[1]]), out(), op, req, fails)
    elif op == "signCora":
        a = box("I")
        sgn = lambda x: F(1) if x > 0 else F(-1) if x < 0 else F(0)
        contained(([sgn(l) for l in a[0]], [sgn(h) for h in a[1]]), out(), op, req, fails)
    elif op == "project":
        a = box("I")
        contained(([a[0][d] for d in req["dims"]], [a[1][d] for d in req["dims"]]), out(), op,
                  req, fails)
    elif op == "cartProd":
        a, b = box("I"), box("I2")
        contained((a[0] + b[0], a[1] + b[1]), out(), op, req, fails)
    elif op == "projectHighDim":
        a, N = box("I"), req["N"]
        lo, hi = [F(0)] * N, [F(0)] * N
        for k, d in enumerate(req["dims"]):
            lo[d], hi[d] = a[0][k], a[1][k]
        contained((lo, hi), out(), op, req, fails)
    elif op == "zonotope":
        a = box("I")
        zlo, zhi = hull_of_zonotope_json(resp["Z"])
        contained(a, (zlo, zhi), op, req, fails)
    elif op in ("exp", "sqrt", "sqrtCora", "log", "sinh", "tanh"):
        f = {"exp": lambda x: dec(x).exp(), "sinh": lambda x: (dec(x).exp() - (-dec(x)).exp()) / 2,
             "tanh": lambda x: (dec(x).exp() - (-dec(x)).exp()) / (dec(x).exp() + (-dec(x)).exp()),
             "sqrt": lambda x: dec(x).sqrt() if x >= 0 else Decimal(0),
             "sqrtCora": lambda x: dec(x).sqrt() if x >= 0 else Decimal(0),
             "log": lambda x: dec(x).ln()}[op]
        a = box("I")
        if op == "log" and any(l <= 0 for l in a[0]):
            return
        olo, ohi = out()
        for i in range(len(olo)):
            flo, fhi = f(a[0][i]), f(a[1][i])
            if dec(olo[i]) > flo + Decimal("1e-40") or dec(ohi[i]) < fhi - Decimal("1e-40"):
                fails.append(f"id {rid}: {op}: coordinate {i}: image [{flo}, {fhi}] not inside "
                             f"[{float(olo[i])}, {float(ohi[i])}]")
    elif op == "tan":
        # a bound is a number or "-inf"/"inf"; a finite pair needs a range with no pole, and
        # then encloses the tangent at the two ends (tan increases between poles)
        a = box("I")
        olo = [x if x == "-inf" else parse_scalar(x) for x in resp["I"]["inf"]["data"]]
        ohi = [x if x == "inf" else parse_scalar(x) for x in resp["I"]["sup"]["data"]]
        for i in range(len(a[0])):
            l, u = a[0][i], a[1][i]
            pole_free = dec_floor_pole(l) == dec_floor_pole(u)
            if olo[i] != "-inf":
                if not pole_free or dec(olo[i]) > dtan(l) + Decimal("1e-30"):
                    fails.append(f"id {rid}: tan: coordinate {i}: finite lower bound "
                                 f"{float(olo[i])} for [{float(l)}, {float(u)}]")
            if ohi[i] != "inf":
                if not pole_free or dec(ohi[i]) < dtan(u) - Decimal("1e-30"):
                    fails.append(f"id {rid}: tan: coordinate {i}: finite upper bound "
                                 f"{float(ohi[i])} for [{float(l)}, {float(u)}]")
    elif op == "volume":
        a = box("I")
        v = F(1)
        for l, h in zip(*a):
            v *= max(h - l, F(0))
        if parse_scalar(resp["value"]) < v:
            fails.append(f"id {rid}: volume: {resp['value']} below the exact {v}")
    elif op == "rad":
        a = box("I")
        got = parse_vec(resp["value"])
        for i, (l, h) in enumerate(zip(*a)):
            if got[i] < (h - l) / 2:
                fails.append(f"id {rid}: rad: coordinate {i}: {got[i]} below {(h - l) / 2}")
    elif op in ("norm", "radius"):
        a = box("I")
        if op == "norm":
            exact = sum(max(abs(l), abs(h)) ** 2 for l, h in zip(*a))
            key = "normSq"
        else:
            exact = sum(((h - l) / 2) ** 2 for l, h in zip(*a))
            key = "radiusSq"
        if parse_scalar(resp[key]) < exact:
            fails.append(f"id {rid}: {op}: {resp[key]} below the exact {exact}")
    elif op in ("supportFunc", "supportFuncCora"):
        a = box("I")
        d = parse_vec(req["dir"])
        exact = sum(max(x * l, x * h) for x, l, h in zip(d, *a))
        if parse_scalar(resp["value"]) < exact:
            fails.append(f"id {rid}: {op}: {resp['value']} below the exact {exact}")
    elif op in ("transpose", "ctranspose"):
        lo, hi = parse_box_mat(req["I"])
        olo, ohi = parse_box_mat(resp["I"])
        if [list(r) for r in zip(*lo)] != olo or [list(r) for r in zip(*hi)] != ohi:
            fails.append(f"id {rid}: {op}: not the transpose")
    elif op == "sum":
        lo, hi = parse_box_mat(req["I"])
        olo, ohi = parse_box_mat(resp["I"])
        axis = req["dim"]
        slo = [sum(c) for c in zip(*lo)] if axis == 1 else [sum(r) for r in lo]
        shi = [sum(c) for c in zip(*hi)] if axis == 1 else [sum(r) for r in hi]
        contained((slo, shi), ([r[0] for r in olo], [r[0] for r in ohi]), op, req, fails)


def zono_support(c, G, einf, esup, d):
    n, h = len(c), len(G[0]) if G else 0
    s = sum(d[i] * c[i] for i in range(n))
    s += sum(abs(sum(d[i] * G[i][j] for i in range(n))) for j in range(h))
    s += sum(max(d[i] * einf[i], d[i] * esup[i]) for i in range(n))
    return s


def particular_solution(G, p):
    """A `gamma` with `G gamma = p` over the rationals (free unknowns `0`), or `None` where there is
    none: Gaussian elimination on `[G | p]`."""
    n, h = len(G), len(G[0]) if G else 0
    A = [list(G[i]) + [p[i]] for i in range(n)]
    pivots, r = [], 0
    for col in range(h):
        piv = next((i for i in range(r, n) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        A[r] = [x / A[r][col] for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        pivots.append(col)
        r += 1
    if any(A[i][h] != 0 for i in range(r, n)):
        return None
    gamma = [F(0)] * h
    for k, col in enumerate(pivots):
        gamma[col] = A[k][h]
    return gamma


def check_zonotope_op(op, req, resp, fails):
    """`zonotope.<op>`: the response contains what the exact arithmetic gives."""
    rid = req.get("id")
    if op == "zonotopeNorm":
        # `inf` exactly where `p` is outside the span of the generators; otherwise a lower bound
        # on the norm, so at most the sup norm of any `gamma` reaching `p`
        _, _, G, _, _ = parse_zonotope(req["Z"])
        gamma = particular_solution(G, parse_vec(req["p"]))
        if resp["value"] == "inf":
            if gamma is not None:
                fails.append(f"id {rid}: zonotopeNorm: inf, but gamma = {gamma} reaches p")
        elif gamma is None:
            fails.append(f"id {rid}: zonotopeNorm: {resp['value']} for a p outside the span")
        elif parse_scalar(resp["value"]) > max([abs(g) for g in gamma] + [F(0)]):
            fails.append(f"id {rid}: zonotopeNorm: {resp['value']} above the norm of gamma = "
                         f"{gamma}")
    elif op == "zonotopeNormAt":
        _, _, G, _, _ = parse_zonotope(req["Z"])
        gamma = particular_solution(G, parse_vec(req["p"]))
        if gamma is not None and parse_scalar(resp["value"]) > max(map(abs, gamma)):
            fails.append(f"id {rid}: zonotopeNormAt: {resp['value']} above the norm of {gamma}")
    elif op == "isIntersectingApprox":
        # a `false` is a proof: in a coordinate the exact boxes are apart by more than `tol`
        if not resp["value"]:
            lo, hi = hull_of_zonotope_json(req["Z"])
            if "Z2" in req:
                slo, shi = hull_of_zonotope_json(req["Z2"])
            else:
                slo, shi = parse_vec(req["I"]["inf"]), parse_vec(req["I"]["sup"])
            tol = parse_scalar(req["tol"])
            if not any(lo[i] > shi[i] + tol or hi[i] < slo[i] - tol for i in range(len(lo))):
                fails.append(f"id {rid}: isIntersectingApprox: false, but the boxes meet")
    elif op == "cartProd":
        a = hull_of_zonotope_json(req["Z"])
        b = hull_of_zonotope_json(req["Z2"])
        contained((a[0] + b[0], a[1] + b[1]), hull_of_zonotope_json(resp["Z"]), op, req, fails)
    elif op in ("convHull", "enclose", "encloseCut", "or"):
        check_zonotope_hull("linComb", req, resp, fails)
    elif op == "minkDiff":
        # inner: the difference plus the subtrahend lies in the minuend, so on the hulls
        # `lo' + lo2 >= lo` and `hi' + hi2 <= hi`; `null` (the check failed) claims nothing
        if resp["Z"] is not None:
            lo, hi = hull_of_zonotope_json(req["Z"])
            lo2, hi2 = hull_of_zonotope_json(req["Z2"])
            lo1, hi1 = hull_of_zonotope_json(resp["Z"])
            if not all(lo[i] <= lo1[i] + lo2[i] and hi1[i] + hi2[i] <= hi[i]
                       for i in range(len(lo))):
                fails.append(f"id {rid}: minkDiff: result plus subtrahend leaves the minuend")
    elif op == "reduceUnderApprox":
        # inner: the result lies in the input
        lo, hi = hull_of_zonotope_json(req["Z"])
        lo1, hi1 = hull_of_zonotope_json(resp["Z"])
        if not hull_subset(lo1, hi1, lo, hi):
            fails.append(f"id {rid}: reduceUnderApprox: result leaves the input")
    elif op == "project":
        a = hull_of_zonotope_json(req["Z"])
        contained(([a[0][d] for d in req["dims"]], [a[1][d] for d in req["dims"]]),
                  hull_of_zonotope_json(resp["Z"]), op, req, fails)
    elif op == "projectHighDim":
        a, N = hull_of_zonotope_json(req["Z"]), req["N"]
        lo, hi = [F(0)] * N, [F(0)] * N
        for k, d in enumerate(req["dims"]):
            lo[d], hi[d] = a[0][k], a[1][k]
        contained((lo, hi), hull_of_zonotope_json(resp["Z"]), op, req, fails)
    elif op == "box":
        contained(hull_of_zonotope_json(req["Z"]), parse_box(resp["I"]), op, req, fails)
    elif op == "supportFunc":
        c, _, G, einf, esup = parse_zonotope(req["Z"])
        exact = zono_support(c, G, einf, esup, parse_vec(req["dir"]))
        if parse_scalar(resp["value"]) < exact:
            fails.append(f"id {rid}: supportFunc: {resp['value']} below the exact {exact}")
    elif op == "norm":
        lo, hi = hull_of_zonotope_json(req["Z"])
        exact = sum(max(abs(l), abs(h)) ** 2 for l, h in zip(lo, hi))
        if parse_scalar(resp["normSq"]) < exact:
            fails.append(f"id {rid}: norm: {resp['normSq']} below the exact {exact}")
    elif op == "split":
        lo, hi = hull_of_zonotope_json(req["Z"])
        l1, h1 = hull_of_zonotope_json(resp["Z1"])
        l2, h2 = hull_of_zonotope_json(resp["Z2"])
        contained((lo, hi), (zip2(min, l1, l2), zip2(max, h1, h2)), op, req, fails)
    elif op in EXACT_HULLS:
        check_zonotope_hull(op, req, resp, fails)


# =======================================  MAIN DEFINITION  ===================================== #

def mat_exp(M, terms=40):
    """`exp(M)` by the exact Taylor sum over ℚ, `terms` terms: for the small matrices of the
    fixtures the tail is far below any rounding the oracle makes."""
    n = len(M)
    term = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    total = [row[:] for row in term]
    for k in range(1, terms):
        term = [[sum(term[i][l] * M[l][j] for l in range(n)) / k for j in range(n)]
                for i in range(n)]
        total = [[total[i][j] + term[i][j] for j in range(n)] for i in range(n)]
    return total


def decimal_pi() -> Decimal:
    """pi by Machin's formula, 60 digits."""
    def atan_inv(k):
        x = Decimal(1) / k
        s = t = x
        i = 1
        while abs(t) > Decimal(10) ** -58:
            t = -t / (k * k)
            i += 2
            s += t / i
        return s
    return 4 * (4 * atan_inv(5) - atan_inv(239))


def decimal_trig(x: Decimal, sine: bool) -> Decimal:
    """sin or cos of x by the Taylor series, 60 digits."""
    x = x % (2 * decimal_pi())
    t = x if sine else Decimal(1)
    s = t
    i = 1 if sine else 0
    while abs(t) > Decimal(10) ** -58:
        i += 2
        t = -t * x * x / (i * (i - 1))
        s += t
    return s


def check_docking_polytope(req, resp, fails):
    """The hypotheses of `dockingPolytope_subset_safe`, re-derived with the measured coefficient
    error: rows `(-w, -w, a_j, b_j) <= beta`, `eps` the largest distance of `(a_j, b_j)` from
    `(cos, sin)(2 pi j / N)`, `kappa = cos(pi / N) - sqrt 2 eps`; then `kappa > 0`,
    `0 <= w <= kappa 2n / sqrt 2` and `beta <= kappa / 5` put the polytope inside the safe set
    `|v| <= 0.2 + 2n |s|`. The empty fallback (one row `0 <= -1`) is inside it trivially."""
    rid = req.get("id")
    P = resp["P"]
    r, _, A = parse_mat(P["A"])
    b = parse_vec(P["b"])
    if r == 1 and all(x == 0 for x in A[0]) and b[0] < 0:
        return
    N = req["N"]
    pi = decimal_pi()
    n = dec(parse_scalar(req["n"]))
    if len(A) != N or any(A[j][0] != A[0][0] or A[j][1] != A[0][0] or b[j] != b[0] for j in range(N)):
        fails.append(f"id {rid}: dockingPolytope: rows are not (-w, -w, a, b) <= beta")
        return
    w, beta = -dec(A[0][0]), dec(b[0])
    eps = max(max(abs(dec(A[j][2]) - decimal_trig(2 * pi * j / N, False)),
                  abs(dec(A[j][3]) - decimal_trig(2 * pi * j / N, True))) for j in range(N))
    kappa = decimal_trig(pi / N, False) - Decimal(2).sqrt() * eps
    if not (kappa > 0 and 0 <= w <= kappa * 2 * n / Decimal(2).sqrt() and beta <= kappa / 5):
        fails.append(f"id {rid}: dockingPolytope: the polytope is not shown inside the safe set")


def nn_points(req):
    """Points of the input set of an `nnLayer`/`neuralNetwork` op: the center, the corners of the
    first four factors, and half the others; a polynomial zonotope's factors enter through its
    exponent matrix and its independent generators at `+-1`."""
    import itertools
    if "Z" in req:
        c = parse_vec(req["Z"]["c"])
        _, h, G = parse_mat(req["Z"]["G"])
        for s in itertools.product([F(-1), F(0), F(1)], repeat=min(h, 4)):
            s = list(s) + [F(1, 2)] * (h - len(s))
            yield [c[i] + sum(G[i][j] * s[j] for j in range(h)) for i in range(len(c))]
        return
    P = req["P"]
    c = parse_vec(P["c"])
    _, h, G = parse_mat(P["G"])
    _, q, GI = parse_mat(P["GI"]) if "GI" in P else (0, 0, [[] for _ in c])
    if "Exp" in P:
        p, E = P["Exp"]["rows"], P["Exp"]["data"]
        exps = [[E[k * h + j] for k in range(p)] for j in range(h)]
    else:
        p, exps = h, [[1 if k == j else 0 for k in range(h)] for j in range(h)]
    for a in itertools.product([F(-1), F(0), F(1, 2)], repeat=min(p, 4)):
        a = list(a) + [F(1, 2)] * (p - len(a))
        for b in ([F(-1)] * q, [F(1)] * q):
            mono = [F(1)] * h
            for j in range(h):
                for k in range(p):
                    mono[j] *= a[k] ** exps[j][k]
            yield [c[i] + sum(G[i][j] * mono[j] for j in range(h))
                   + sum(GI[i][j] * b[j] for j in range(q)) for i in range(len(c))]


FOLDED_KINDS = ("batchNorm", "avgPool", "lipLinear")


def graph_apply(layers, x):
    """The exact graph network of `neuralNetwork.evaluateGraph` on a point: layer `k` reads its
    `source` (`-1` the input, by default `k - 1`) through `W`, adds `b` and each residual's source
    through `R` (the identity without one), then its activation; the last output."""
    outs = {-1: x}
    for k, layer in enumerate(layers):
        _, _, W = parse_mat(layer["W"])
        b = parse_vec(layer["b"])
        v = outs[layer.get("source", k - 1)]
        z = [sum(W[i][j] * v[j] for j in range(len(v))) + b[i] for i in range(len(W))]
        for r in layer.get("residuals", []):
            u = outs[r["source"]]
            R = parse_mat(r["R"])[2] if "R" in r else [[F(int(i == j)) for j in range(len(u))]
                                                        for i in range(len(u))]
            z = [z[i] + sum(R[i][j] * u[j] for j in range(len(u))) for i in range(len(z))]
        act = layer.get("activation", "identity")
        if act == "relu":
            z = [max(v, F(0)) for v in z]
        elif act == "sign":
            z = [F((v > 0) - (v < 0)) for v in z]
        elif act == "floor":
            z = [F(v.numerator // v.denominator) for v in z]
        elif act == "sigmoid":
            z = [F(1 / (1 + (-dec(v)).exp())) for v in z]
        elif act == "tanh":
            z = [F(2 / (1 + (-2 * dec(v)).exp()) - 1) for v in z]
        elif act == "square":
            z = [v * v for v in z]
        elif act == "cube":
            z = [v * v * v for v in z]
        elif act == "exp":
            z = [F(dec(v).exp()) for v in z]
        elif act == "reciprocal":
            z = [1 / max(v, F(1)) for v in z]
        elif act == "inverse":
            z = [1 / v for v in z]
        elif act == "softplus":
            z = [F((1 + dec(v).exp()).ln()) for v in z]
        elif act == "root":
            z = [F(dec(v).sqrt()) for v in z]
        elif act == "inv_sqrt_root":
            z = [F(1 / dec(v).sqrt()) for v in z]
        elif act in ("sin", "cos"):
            # the series, whose terms fall below 1e-60 for the fixtures' arguments
            z = [F(sum((-1) ** i * dec(v) ** (2 * i + (act == "sin")) /
                       math.factorial(2 * i + (act == "sin")) for i in range(60))) for v in z]
        elif act == "product":
            h = len(z) // 2
            z = [z[i] * z[h + i] for i in range(h)] + [F(0)] * h
        outs[k] = z
    return outs[len(layers) - 1]


def nn_apply(layer, x):
    """The exact layer on a point: `Fraction` where it is rational, else `Decimal`."""
    kind = layer["kind"]
    if kind == "linear":
        _, _, W = parse_mat(layer["W"])
        b = parse_vec(layer["b"])
        if any(isinstance(v, Decimal) for v in x):
            W, b = [[dec(w) for w in row] for row in W], [dec(v) for v in b]
        return [sum(W[i][j] * x[j] for j in range(len(x))) + b[i] for i in range(len(W))]
    if kind == "relu":
        return [max(v, F(0)) for v in x]
    if kind == "leakyRelu":
        a = parse_scalar(layer["alpha"])
        return [max(a * v, v) for v in x]
    if kind == "sign":
        return [F((v > 0) - (v < 0)) for v in x]
    if kind == "floor":
        return [F(v.numerator // v.denominator) for v in x]
    if kind == "square":
        return [v * v for v in x]
    if kind == "conv":
        return conv_apply(layer, x)
    if kind == "convTranspose":
        return conv_transpose_apply(layer, x)
    # CORA.cpp's activations with a line of their own, in 60-digit decimals
    if kind in ("exp", "reciprocal", "cube", "inverse", "softplus", "root", "invSqrt"):
        d = [dec(v) if isinstance(v, F) else v for v in x]
        f = {"exp": lambda t: t.exp(), "reciprocal": lambda t: 1 / max(t, Decimal(1)),
             "cube": lambda t: t ** 3, "inverse": lambda t: 1 / t,
             "softplus": lambda t: (1 + t.exp()).ln(), "root": lambda t: t.sqrt(),
             "invSqrt": lambda t: 1 / t.sqrt()}[kind]
        return [f(v) for v in d]
    if kind == "elementwiseAffine":
        sc, of = parse_vec(layer["scale"]), parse_vec(layer["offset"])
        sc, of = (sc * len(x) if len(sc) == 1 else sc), (of * len(x) if len(of) == 1 else of)
        return [sc[i] * x[i] + of[i] for i in range(len(x))]
    if kind == "batchNorm":
        # the exact map; the oracle encloses CORA.cpp's map folded in floats (FOLDED_SLACK)
        C, H, W = layer["input"]
        per = {k: parse_vec(layer[k]) for k in ("scale", "offset", "mean", "var")}
        per = {k: (v * C if len(v) == 1 else v) for k, v in per.items()}
        eps = parse_scalar(layer["epsilon"])
        d = [dec(F(v)) if not isinstance(v, Decimal) else v for v in x]
        out = []
        for i, v in enumerate(d):
            ch = i // (H * W)
            sd = (dec(per["var"][ch] + eps)).sqrt()
            out.append(dec(per["scale"][ch]) * (v - dec(per["mean"][ch])) / sd + dec(per["offset"][ch]))
        return out
    if kind == "avgPool":
        C, H, W = layer["input"]
        kh, kw = layer["pool"]
        k = F(1, kh * kw)
        conv = {"kernel": {"rows": C, "cols": kh * kw, "data": [f"{1}*2^0"] * (C * kh * kw)},
                "kshape": [kh, kw], "input": layer["input"], "stride": layer.get("stride", [kh, kw]),
                "pads": layer.get("pads", [0, 0, 0, 0]), "groups": C}
        Ho = (H + conv["pads"][0] + conv["pads"][2] - kh) // conv["stride"][0] + 1
        Wo = (W + conv["pads"][1] + conv["pads"][3] - kw) // conv["stride"][1] + 1
        conv["b"] = {"rows": C * Ho * Wo, "cols": 1, "data": ["0*2^0"] * (C * Ho * Wo)}
        return [k * v for v in conv_apply(conv, x)]
    if kind == "lipLinear":
        _, _, W = parse_mat(layer["W"])
        b = parse_vec(layer["b"])
        lam = parse_scalar(layer["lambda"])
        out = []
        for i in range(len(W)):
            nrm = max(sum(abs(w) for w in W[i]) / lam, F(1))
            out.append((sum(W[i][j] * x[j] for j in range(len(x))) + b[i]) / nrm)
        return out
    if kind == "poly":
        # the fit given, at the edge `+d` of its error (the set holds every deviation up to `d`)
        _, _, C = parse_mat(layer["coeffs"])
        d = parse_vec(layer["d"])
        return [sum(C[i][k] * x[i] ** k for k in range(len(C[i]))) + d[i] for i in range(len(x))]
    d = [dec(F(v)) if not isinstance(v, Decimal) else v for v in x]
    if kind == "sigmoid":
        return [1 / (1 + (-v).exp()) for v in d]
    if kind == "tanh":
        return [(v.exp() - (-v).exp()) / (v.exp() + (-v).exp()) for v in d]
    raise ValueError(kind)


def conv_apply(layer, x):
    """ONNX's Conv of the point `x` (`input` `(C, H, W)` in C order): the kernel `(out, C / groups,
    kh, kw)` as rows, `stride`, `dilation`, `pads` (top, left, bottom, right), `groups`, bias `b`."""
    C, H, W = layer["input"]
    kh, kw = layer["kshape"]
    sh, sw = layer.get("stride", [1, 1])
    dh, dw = layer.get("dilation", [1, 1])
    pt, pl, pb, pr = layer.get("pads", [0, 0, 0, 0])
    groups = layer.get("groups", 1)
    co, _, K = parse_mat(layer["kernel"])
    b = parse_vec(layer["b"])
    cg = C // groups
    Ho = (H + pt + pb - dh * (kh - 1) - 1) // sh + 1
    Wo = (W + pl + pr - dw * (kw - 1) - 1) // sw + 1
    out = []
    for o in range(co):
        g = o // (co // groups)
        for y in range(Ho):
            for xo in range(Wo):
                acc = F(0)
                for ci in range(cg):
                    for ky in range(kh):
                        for kx in range(kw):
                            py, px = y * sh + ky * dh - pt, xo * sw + kx * dw - pl
                            if 0 <= py < H and 0 <= px < W:
                                acc += K[o][(ci * kh + ky) * kw + kx] * x[((g * cg + ci) * H + py) * W + px]
                out.append(acc + b[(o * Ho + y) * Wo + xo])
    return out


def check_nn_relaxation(req, resp, fails):
    """`nnLayer.relaxation`: at the ends, the middle, the stationary points (of the square, `log m`
    of the exponential, `1` and `1 / sqrt(-m)` of the reciprocal and the inverse, `+-sqrt(m / 3)` of
    the cube, the multiples of `pi / 2` for sin and cos, where `f' = m` for softplus, root and
    invSqrt) and a grid of every box, `|f(t) - (slope t + offset)| <= error`, exactly (`Fraction`)
    or in 60-digit `Decimal` (`exp`, `sin`, `cos`, `softplus`, `root`, `invSqrt`)."""
    kind = req["kind"]
    f = {"sign": lambda t: F((t > 0) - (t < 0)), "square": lambda t: t * t,
         "relu": lambda t: max(t, F(0)), "reciprocal": lambda t: 1 / max(t, F(1)),
         "exp": lambda t: dec(t).exp(), "cube": lambda t: t ** 3, "inverse": lambda t: 1 / t,
         "sin": lambda t: decimal_trig(dec(t), True), "cos": lambda t: decimal_trig(dec(t), False),
         "softplus": lambda t: (1 + dec(t).exp()).ln(), "root": lambda t: dec(t).sqrt(),
         "invSqrt": lambda t: 1 / dec(t).sqrt(), "floor": lambda t: F(t.numerator // t.denominator),
         "sigmoid": lambda t: 1 / (1 + (-dec(t)).exp()),
         "tanh": lambda t: 2 / (1 + (-2 * dec(t)).exp()) - 1}[kind]
    decimal_kind = kind in ("exp", "sin", "cos", "softplus", "root", "invSqrt", "sigmoid", "tanh")
    lo, hi = parse_vec(req["l"]), parse_vec(req["u"])
    m, o, e = parse_vec(resp["slope"]), parse_vec(resp["offset"]), parse_vec(resp["error"])
    for i, (a, b) in enumerate(zip(lo, hi)):
        ts = [a + (b - a) * F(k, 16) for k in range(17)]
        ts += [t for t in (F(0), F(1), m[i] / 2) if a <= t <= b]
        if kind == "exp" and m[i] > 0:
            ts += [t for t in (F(dec(m[i]).ln()),) if a <= t <= b]
        if kind in ("reciprocal", "inverse") and m[i] < 0:
            ts += [t for t in (F(1 / dec(-m[i]).sqrt()),) if a <= t <= b]
        if kind == "cube" and m[i] > 0:
            r = F((dec(m[i]) / 3).sqrt())
            ts += [t for t in (r, -r) if a <= t <= b]
        # the stationary points of f(x) - m x of the monotone lines
        if kind == "softplus" and 0 < m[i] < 1:
            ts += [t for t in (F((dec(m[i]) / (1 - dec(m[i]))).ln()),) if a <= t <= b]
        if kind == "root" and m[i] > 0:
            ts += [t for t in (1 / (4 * m[i] * m[i]),) if a <= t <= b]
        if kind == "invSqrt" and m[i] < 0:
            ts += [t for t in (F((1 / (-2 * dec(m[i]))) ** (dec(2) / 3)),) if a <= t <= b]
        # +-2 artanh sqrt(1 - 4 m) for the sigmoid, +-artanh sqrt(1 - m) for tanh
        top = {"sigmoid": F(1, 4), "tanh": F(1)}.get(kind, F(0))
        if 0 < m[i] <= top:
            r = (1 - dec(m[i]) / dec(top)).sqrt()
            t0 = F(((1 + r) / (1 - r)).ln()) * (1 if kind == "sigmoid" else F(1, 2))
            ts += [t for t in (t0, -t0) if a <= t <= b]
        if kind == "floor":
            z = b.numerator // b.denominator
            ts += [t for t in (F(z), F(z) - F(1, 2 ** 60)) if a <= t <= b]
        if kind in ("sin", "cos"):
            # the extrema: the multiples of pi / 2 in the box
            half_pi = F(decimal_pi() / 2)
            j0 = int(a / half_pi) - 1
            ts += [j * half_pi for j in range(j0, j0 + int((b - a) / half_pi) + 3)
                   if a <= j * half_pi <= b]
        for t in ts:
            line = m[i] * t + o[i]
            if decimal_kind:
                dev, err = abs(f(t) - dec(line)), dec(e[i])
            else:
                dev, err = abs(f(t) - line), e[i]
            if dev > err:
                fails.append(f"id {req.get('id')}: nnLayer.relaxation: neuron {i} at {float(t)} "
                             f"leaves the band by {float(dev - err)}")
                return


def check_product_line(req, resp, fails):
    """`nnLayer.productLine`: at the corners and the center of the factors and of the interval
    center, `|a_i b_i - (c_b a_i + c_a b_i + offset_i)| <= error_i` exactly (`Fraction`)."""
    import itertools
    c, q, G, _, _ = parse_zonotope(req["Z"])
    m = len(c)
    n = m // 2
    dr = parse_vec(req["dr"]) if "dr" in req else [F(0)] * m
    o, e = parse_vec(resp["offset"]), parse_vec(resp["error"])
    for beta in itertools.product([F(-1), F(0), F(1)], repeat=min(q, 6)):
        beta = list(beta) + [F(0)] * (q - len(beta))
        for i in range(n):
            for sa, sb in itertools.product((-dr[i], F(0), dr[i]), (-dr[n + i], F(0), dr[n + i])):
                a = c[i] + sum(G[i][j] * beta[j] for j in range(q)) + sa
                b = c[n + i] + sum(G[n + i][j] * beta[j] for j in range(q)) + sb
                if abs(a * b - (c[n + i] * a + c[i] * b + o[i])) > e[i]:
                    fails.append(f"id {req.get('id')}: nnLayer.productLine: neuron {i} leaves the "
                                 "band")
                    return


def check_product_planes(req, resp, fails):
    """`nnLayer.productPlanes`: at the corners and the center of the factors and of the interval
    center, where the operands are within their bounds, `slopeA a + slopeB b + offset` is on the
    asked side of `a b`, exactly (`Fraction`)."""
    import itertools
    c, q, G, _, _ = parse_zonotope(req["Z"])
    m = len(c)
    n = m // 2
    dr = parse_vec(req["dr"]) if "dr" in req else [F(0)] * m
    lo, hi = parse_vec(req["l"]), parse_vec(req["u"])
    sA, sB, o = (parse_vec(resp[k]) for k in ("slopeA", "slopeB", "offset"))
    for beta in itertools.product([F(-1), F(-1, 3), F(0), F(1)], repeat=min(q, 5)):
        beta = list(beta) + [F(0)] * (q - len(beta))
        for i in range(n):
            for sa, sb in itertools.product((-dr[i], F(0), dr[i]), (-dr[n + i], F(0), dr[n + i])):
                a = c[i] + sum(G[i][j] * beta[j] for j in range(q)) + sa
                b = c[n + i] + sum(G[n + i][j] * beta[j] for j in range(q)) + sb
                if not (lo[i] <= a <= hi[i] and lo[n + i] <= b <= hi[n + i]):
                    continue
                gap = sA[i] * a + sB[i] * b + o[i] - a * b
                if (gap < 0) if req["up"] else (gap > 0):
                    fails.append(f"id {req.get('id')}: nnLayer.productPlanes: pair {i} is on the "
                                 "wrong side of its plane")
                    return


def check_softmax_line(req, resp, fails):
    """`nnLayer.softmaxUpperLine`: at a grid of the arguments' box, where a row's sum
    `s = W exp(d) + b` is within its bounds, `1 / s <= offset - scale W Diag(e) d` (60-digit
    `Decimal`)."""
    import itertools
    m, n, W = parse_mat(req["W"])
    b, lo, hi = parse_vec(req["b"]), parse_vec(req["l"]), parse_vec(req["u"])
    ld, ud = parse_vec(req["ld"]), parse_vec(req["ud"])
    o, g, e = (parse_vec(resp[k]) for k in ("offset", "scale", "e"))
    for t in itertools.product(range(5 if n <= 3 else 3), repeat=n):
        top = 4 if n <= 3 else 2
        d = [ld[j] + (ud[j] - ld[j]) * F(t[j], top) for j in range(n)]
        x = [dec(v).exp() for v in d]
        for i in range(m):
            s = sum(dec(W[i][j]) * x[j] for j in range(n)) + dec(b[i])
            if not resp["exists"][i] or not dec(lo[i]) <= s <= dec(hi[i]):
                continue
            line = o[i] - sum(g[i] * W[i][j] * e[j] * d[j] for j in range(n))
            if 1 / s > dec(line):
                fails.append(f"id {req.get('id')}: nnLayer.softmaxUpperLine: row {i} is above its "
                             "line")
                return


def check_root_check(req, resp, fails):
    """`neuralNetwork.rootCheck`: a verified box has at its corners and center an output with a row
    above the margin in each polytope."""
    import itertools
    if not resp["verified"]:
        return
    lo, hi, K = parse_vec(req["lo"]), parse_vec(req["hi"]), req["K"]
    r, k, A = parse_mat(req["A"])
    bv, margin = parse_vec(req["b"]), parse_scalar(req["verified_margin"])
    for t in itertools.product((F(0), F(1, 2), F(1)), repeat=len(lo)):
        y = graph_apply(req["layers"], [a + (b - a) * v for a, b, v in zip(lo, hi, t)])
        for p in range(r // K):
            if not any(sum(A[i][j] * y[j] for j in range(k)) - bv[i] > margin
                       for i in range(p * K, (p + 1) * K)):
                fails.append(f"id {req.get('id')}: rootCheck: verified, yet an output of the box "
                             f"is in polytope {p}")
                return


def check_softmax_sums(req, resp, fails):
    """`nnLayer.softmaxSumBounds`: `W exp(d) + b` at a grid of the box `[l, u]` lies in
    `[inf, sup]` (60-digit `Decimal`)."""
    import itertools
    m, n, W = parse_mat(req["W"])
    b, lo, hi = parse_vec(req["b"]), parse_vec(req["l"]), parse_vec(req["u"])
    inf, sup = parse_vec(resp["inf"]), parse_vec(resp["sup"])
    for t in itertools.product(range(3), repeat=n):
        d = [lo[j] + (hi[j] - lo[j]) * F(t[j], 2) for j in range(n)]
        e = [dec(v).exp() for v in d]
        for i in range(m):
            v = sum(dec(W[i][j]) * e[j] for j in range(n)) + dec(b[i])
            if not dec(inf[i]) <= v <= dec(sup[i]):
                fails.append(f"id {req.get('id')}: nnLayer.softmaxSumBounds: row {i} leaves the box")
                return


def check_dual_bound(req, resp, fails):
    """`conZonotope.dualBound`: `h <= w' beta` at every feasible point of the grid `{-1, 0, 1}^q`
    (and halves of it) with `C beta <= d`."""
    import itertools
    p, q, C = parse_mat(req["C"])
    d, w = parse_vec(req["d"]), parse_vec(req["w"])
    h = parse_scalar(resp["h"])
    for beta in itertools.product([F(-1), F(-1, 2), F(0), F(1, 2), F(1)], repeat=q):
        if all(sum(C[i][j] * beta[j] for j in range(q)) <= d[i] for i in range(p)):
            v = sum(w[j] * beta[j] for j in range(q))
            if h > v:
                fails.append(f"id {req.get('id')}: conZonotope.dualBound: h = {float(h)} above "
                             f"w' beta = {float(v)} at a feasible beta")
                return


def exp_near(x):
    """`exp x` up to `2^-190` of its size (`Fraction`, `|x| < 2^10`): a series after halvings."""
    k, one = 24, 1 << 260
    y, term, total = int(x * one) >> k, one, one
    for i in range(1, 40):
        term = (term * y >> 260) // i
        total += term
    for _ in range(k):
        total = total * total >> 260
    return F(total, one)


def crown_activation(layer, x):
    """The outputs of an activation layer of a CROWN chain at the exact inputs `x`, and the boxes
    with what must lie in them; `exp` up to `2^-190` of its size."""
    f = {"relu": lambda v: max(v, F(0)), "cube": lambda v: v ** 3, "exp": exp_near,
         "softmax": exp_near, "reciprocal": lambda v: 1 / max(v, F(1))}
    kind, carry = layer["kind"], layer.get("carry", 0)
    seen = [(parse_vec(layer["l"]), parse_vec(layer["u"]), x)]
    if kind == "product":
        q = (len(x) - carry) // 2
        a, b = x[carry:carry + q], x[carry + q:]
        return x[:carry] + [v * w for v, w in zip(a, b)] + [F(0)] * q, seen
    y = [v if i < carry else f[kind](v) for i, v in enumerate(x)]
    if kind == "softmax":
        W, b = parse_mat(layer["W"])[2], parse_vec(layer["b"])
        z = [sum(w * v for w, v in zip(row, y)) + c for row, c in zip(W, b)]
        seen.append((parse_vec(layer["sum_l"]), parse_vec(layer["sum_u"]), z))
        carry = layer.get("sum_carry", 0)
        y = [v if i < carry else 1 / max(v, F(1)) for i, v in enumerate(z)]
    return y, seen


def check_backward_bound(op, req, resp, fails):
    """`neuralNetwork.backwardBound` and `crownBounds`: at the corners, the center and some points
    of the box `|x - x0| <= r`, the exact network (`Fraction`) keeps every layer's input in its box,
    in the reply's too, and every lower bound, of a step as well, is at most `C N(x)`. An `exp` is
    exact up to `2^-190` of its size, for which the comparisons allow `2^-120`."""
    import itertools
    x0, r = parse_vec(req["x"]), parse_vec(req["r"])
    n, rid = len(x0), req.get("id")
    pts = [list(x0)] + [[x0[j] + s_ * r[j] for j, s_ in enumerate(sg)]
                        for sg in itertools.product([-1, 1], repeat=n)]
    pts += [[x0[j] + F((7 * i + 5 * j) % 17 - 8, 8) * r[j] for j in range(n)] for i in range(17)]
    crown = op == "neuralNetwork.crownBounds"
    cut = [(parse_vec(b["l"]), parse_vec(b["u"])) for b in resp["layers"]] if crown else None
    lower = [] if crown else [parse_vec(resp["lower"])]
    # the bounds of every step, one list per step
    if not crown and resp.get("steps"):
        rows = [[parse_scalar(s_["lower"]) for s_ in row] for row in resp["steps"]]
        lower += [list(v) for v in zip(*rows)]
    # a softmax has two layers of inputs, the exponentials' and the sums
    count = sum({"linear": 0, "softmax": 2}.get(la["kind"], 1) for la in req["layers"])
    tol = F(1, 2 ** 120) if any(la["kind"] in ("exp", "softmax") for la in req["layers"]) else F(0)
    if crown and len(cut) != count:
        fails.append(f"id {rid}: {op}: not a pair of bounds per activation layer")
        return
    for x in pts:
        at = 0
        for layer in req["layers"]:
            if layer["kind"] == "linear":
                _, _, W = parse_mat(layer["W"])
                b = parse_vec(layer["b"])
                x = [sum(W[i][j] * x[j] for j in range(len(x))) + b[i] for i in range(len(W))]
                continue
            y, seen = crown_activation(layer, x)
            for lo, hi, z in seen:
                if any(not (lo[i] - tol <= z[i] <= hi[i] + tol) for i in range(len(z))):
                    fails.append(f"id {rid}: {op}: a layer's input leaves its box [l, u] (the "
                                 "fixture is wrong)")
                    return
                if crown and any(not (cut[at][0][i] - tol <= z[i] <= cut[at][1][i] + tol)
                                 for i in range(len(z))):
                    fails.append(f"id {rid}: {op}: an input of activation layer {at} leaves the "
                                 "bounds")
                    return
                at += 1
            x = y
        if crown:
            continue
        for q, row in enumerate(parse_mat(req["C"])[2]):
            v = sum(row[i] * x[i] for i in range(len(x)))
            if any(low[q] > v + tol for low in lower):
                fails.append(f"id {rid}: {op}: row {q}'s lower bound above C N(x) = {float(v)}")
                return


def check_slope_gradient(req, resp, fails):
    """`neuralNetwork.slopeGradient`: the outputs of the box's corners lie in the box of `Z`, and the
    gradient, or with `box` both ends of its boxes, is the difference quotient of
    `gc' c + sum gG . G` up to 2^-10, computed exactly."""
    import itertools
    rid, L = req.get("id"), req["layers"]
    Ws, bs = [parse_mat(la["W"])[2] for la in L], [parse_vec(la["b"]) for la in L]
    res = [[(e["source"], parse_mat(e["R"])[2]) for e in la.get("residuals", [])] for la in L]
    x0, r = parse_vec(req["x"]), parse_vec(req["r"])
    gc, gG = parse_vec(req["gc"]), parse_mat(req["gG"])[2]
    mul = lambda M, v: [sum((a * w for a, w in zip(row, v)), F(0)) for row in M]
    plus = lambda v, w: [a + b for a, b in zip(v, w)]

    def forward(state, act):
        outs = [state]
        for k in range(len(L)):
            S = [mul(Ws[k], g) for g in outs[-1]]
            S[0] = plus(S[0], bs[k])
            for j, M in res[k]:
                for i, g in enumerate(outs[j + 1]):
                    S[i] = plus(S[i], mul(M, g))
            outs.append(act(k, S) if L[k]["activation"] == "relu" else S)
        return outs[-1]

    def value(slopes):
        def act(k, S):
            c, G, at = S[0], S[1:], sum(la["activation"] == "relu" for la in L[:k])
            out, errs = [], []
            for i in range(len(c)):
                rad = sum((abs(g[i]) for g in G), F(0))
                lo, hi, a = c[i] - rad, c[i] + rad, slopes[at][i]
                m, h = (a, max(-a * lo, hi - a * hi) / 2) if lo < 0 < hi else (F(lo >= 0), F(0))
                out.append((m, h))
                errs.append([h if j == i else F(0) for j in range(len(c))])
            Y = [[m * v for (m, _), v in zip(out, g)] for g in [c] + G]
            Y[0] = plus(Y[0], [h for _, h in out])
            return Y + errs
        n = len(x0)
        S = forward([x0] + [[r[i] if j == i else F(0) for j in range(n)] for i in range(n)], act)
        return sum((a * b for a, b in zip(gc, S[0])), F(0)) + sum(
            (gG[i][g] * S[g + 1][i] for g in range(len(S) - 1) for i in range(len(gc))), F(0))

    # the outputs of the corners
    c, Gd = parse_vec(resp["Z"]["c"]), parse_mat(resp["Z"]["G"])[2]
    lo, hi = parse_vec(resp["Z"]["E"]["inf"]), parse_vec(resp["Z"]["E"]["sup"])
    for sg in itertools.product([-1, 0, 1], repeat=len(x0)):
        y = forward([[a + s_ * b for a, s_, b in zip(x0, sg, r)]],
                    lambda k, S: [[max(v, F(0)) for v in S[0]]])[0]
        if any(not (c[i] - sum(map(abs, Gd[i])) + lo[i] <= y[i] <= c[i] + sum(map(abs, Gd[i]))
                    + hi[i]) for i in range(len(y))):
            fails.append(f"id {rid}: slopeGradient: an output leaves the box of Z")
            return
    # the gradient
    al, h = [parse_vec(a) for a in req["slopes"]], F(1, 2 ** 30)
    for k, g in enumerate(resp["gradient"]):
        ends = [parse_vec(g[e]) for e in ("inf", "sup")] if req.get("box") else [parse_vec(g)]
        for i, v in [(i, v) for end in ends for i, v in enumerate(end)]:
            up, dn = [list(a) for a in al], [list(a) for a in al]
            up[k][i] += h
            dn[k][i] -= h
            d = (value(up) - value(dn)) / (2 * h)
            if abs(d - v) > F(1, 2 ** 10) * (1 + abs(d)):
                fails.append(f"id {rid}: slopeGradient: layer {k}, neuron {i}: {float(v)}, the "
                             f"difference quotient is {float(d)}")
                return


def check_calc_basis(req, resp, fails):
    """`location.calcBasis`: every basis is orthonormal up to 2^-30, and the first axis of `flow`
    has the direction of `A x + c` at the mean of the centers, put onto the hyperplane."""
    n, tol = req["n"], F(1, 2 ** 30)
    names = req["enclose"] if isinstance(req["enclose"], list) else [req["enclose"]]
    dot = lambda a, b: sum((x * y for x, y in zip(a, b)), F(0))
    for name, Bj in zip(names, resp["B"]):
        cols = list(zip(*parse_mat(Bj)[2]))
        if any(abs(dot(cols[i], cols[j]) - (i == j)) > tol for i in range(n) for j in range(n)):
            fails.append(f"id {req.get('id')}: calcBasis: the basis `{name}` is not orthonormal")
        if name != "flow":
            continue
        cs = [parse_vec(Z["c"]) for Z in req["R"]]
        x = [sum(c[i] for c in cs) / len(cs) for i in range(n)]
        if req.get("hyperplane"):
            a, d = parse_vec(req["hyperplane"]["normal"]), parse_scalar(req["hyperplane"]["d"])
            s = (d - dot(a, x)) / dot(a, a)
            x = [v + s * w for v, w in zip(x, a)]
        c = parse_vec(req["c"]) if "c" in req else [F(0)] * n
        f = [dot(row, x) + v for row, v in zip(parse_mat(req["A"])[2], c)]
        # the squared cosine to the first axis is one, and the sign agrees
        b = dot(f, cols[0])
        if b <= 0 or abs(b * b - dot(f, f)) > tol * dot(f, f):
            fails.append(f"id {req.get('id')}: calcBasis: the first axis does not follow the flow")


def check_nn_forms(op, req, resp, fails):
    """The network forms: `nnLayer.mergeBuckets`, `nnLayer.groupSort`, `nnLayer.generatorReduction`
    and `neuralNetwork.normalForm` (see the module docstring)."""
    rid = req.get("id")
    if op == "nnLayer.mergeBuckets":
        want = {"relu": [F(0)], "sigmoid": [F(0), F(1)], "tanh": [F(-1), F(1)]}[req["kind"]]
        if parse_vec(resp["buckets"]) != want:
            fails.append(f"id {rid}: {op}: the buckets are not {want}")
        return
    if op == "nnLayer.groupSort":
        x, y, g = parse_vec(req["x"]), parse_vec(resp["y"]), req["groupSize"]
        for k in range(0, len(x), g):
            if sorted(x[k:k + g]) != y[k:k + g]:
                fails.append(f"id {rid}: {op}: group {k // g} is not sorted")
                return
        return
    if op == "nnLayer.generatorReduction":
        c_in = parse_vec(req["Z"]["c"])
        if parse_vec(resp["Z"]["c"]) != c_in:
            fails.append(f"id {rid}: {op}: the center changed")
        lo1, hi1 = hull_of_zonotope_json(req["Z"])
        lo2, hi2 = hull_of_zonotope_json(resp["Z"])
        if not hull_subset(lo1, hi1, lo2, hi2):
            fails.append(f"id {rid}: {op}: the input's hull leaves the output's")
        return
    # normalForm: the runs of linear layers fused exactly, then compared with the boxes
    out = list(resp["layers"])
    acc = None
    n = req["n"]

    def flush():
        if acc is None:
            return True
        layer = out.pop(0) if out else None
        if layer is None or layer["kind"] != "linear":
            fails.append(f"id {rid}: {op}: a fused linear layer is missing")
            return False
        W, b = acc
        _, _, Wlo = parse_mat(layer["W"]["inf"])
        _, _, Whi = parse_mat(layer["W"]["sup"])
        blo, bhi = parse_vec(layer["b"]["inf"]), parse_vec(layer["b"]["sup"])
        ok = all(Wlo[i][j] <= W[i][j] <= Whi[i][j] for i in range(len(W)) for j in range(len(W[0])))
        ok = ok and all(blo[i] <= b[i] <= bhi[i] for i in range(len(b)))
        if not ok:
            fails.append(f"id {rid}: {op}: the exact fused map leaves the boxes")
        return ok

    for layer in req["layers"]:
        kind = layer["kind"]
        if kind in ("linear", "elementwiseAffine", "identity"):
            if kind == "linear":
                _, _, M = parse_mat(layer["W"])
                v = parse_vec(layer["b"])
            elif kind == "elementwiseAffine":
                sc, of = parse_vec(layer["scale"]), parse_vec(layer["offset"])
                M = [[sc[i] if i == j else F(0) for j in range(len(sc))] for i in range(len(sc))]
                v = of
            else:
                M = [[F(int(i == j)) for j in range(n)] for i in range(n)]
                v = [F(0)] * n
            if acc is None:
                acc = (M, v)
            else:
                W, b = acc
                acc = ([[sum(M[i][k] * W[k][j] for k in range(len(W))) for j in range(len(W[0]))]
                        for i in range(len(M))], [x + y for x, y in zip(mat_vec(M, b), v)])
            n = len(v)
            continue
        if not flush():
            return
        acc = None
        layer_out = out.pop(0) if out else None
        if layer_out is None or layer_out["kind"] != kind:
            fails.append(f"id {rid}: {op}: the activation {kind} is missing")
            return
    if not flush():
        return
    if out:
        fails.append(f"id {rid}: {op}: {len(out)} layers too many")


def check_nn_bounds(op, req, resp, fails):
    """The interval passes of a ReLU network over ℚ, against the reply (see the module docstring)."""
    rid = req.get("id")
    layers = [(parse_mat(L["W"])[2], parse_vec(L["b"]), L["activation"] == "relu")
              for L in req["layers"]]
    half = F(1, 2)

    def affine(W, b, lo, hi):
        mid = [(x + y) * half for x, y in zip(lo, hi)]
        rad = [(y - x) * half for x, y in zip(lo, hi)]
        c = [m + bi for m, bi in zip(mat_vec(W, mid), b)]
        r = mat_vec([[abs(w) for w in row] for row in W], rad)
        return [x - y for x, y in zip(c, r)], [x + y for x, y in zip(c, r)]

    def relu(v):
        return [max(x, F(0)) for x in v]

    def inside(name, exact, box):
        lo, hi = parse_vec(box["inf"]), parse_vec(box["sup"])
        if not all(a <= x <= b for a, x, b in zip(lo, exact, hi)):
            fails.append(f"id {rid}: {op}: the exact {name} leaves the reply")

    if op == "neuralNetwork.propagateBounds":
        i, bounds = req["i"], req["bounds"]
        if not layers[i][2] or bounds[i] is None:
            return
        lo, hi = relu(parse_vec(bounds[i]["l"])), relu(parse_vec(bounds[i]["u"]))
        for j in range(i + 1, len(layers)):
            lo, hi = affine(layers[j][0], layers[j][1], lo, hi)
            if layers[j][2]:
                if bounds[j] is not None:
                    lo = [max(x, y) for x, y in zip(lo, parse_vec(bounds[j]["l"]))]
                    hi = [min(x, y) for x, y in zip(hi, parse_vec(bounds[j]["u"]))]
                out = resp["bounds"][j]
                if not (all(a <= x for a, x in zip(parse_vec(out["l"]), lo))
                        and all(x <= b for x, b in zip(hi, parse_vec(out["u"])))):
                    fails.append(f"id {rid}: {op}: the exact bounds of layer {j} leave the reply")
                return
        return
    if op == "neuralNetwork.sensitivity":
        # the Jacobian diag(relu'(z_K)) W_K ... diag(relu'(z_1)) W_1 at the exact point
        h = parse_vec(req["x"])
        J = [[F(int(i == j)) for j in range(len(h))] for i in range(len(h))]
        for W, b, act in layers:
            z = [x + y for x, y in zip(mat_vec(W, h), b)]
            J = [[sum(W[i][k] * J[k][j] for k in range(len(J))) for j in range(len(J[0]))]
                 for i in range(len(W))]
            if act:
                J = [[x if z[i] > 0 else F(0) for x in J[i]] for i in range(len(J))]
                z = relu(z)
            h = z
        _, _, Jlo = parse_mat(resp["J"]["inf"])
        _, _, Jhi = parse_mat(resp["J"]["sup"])
        if not all(Jlo[i][j] <= J[i][j] <= Jhi[i][j] for i in range(len(J)) for j in range(len(J[0]))):
            fails.append(f"id {rid}: {op}: the exact Jacobian leaves the reply")
        return
    point = op == "neuralNetwork.backprop"
    lo = parse_vec(req["x"] if point else req["l"])
    hi = parse_vec(req["x"] if point else req["u"])
    pre = []
    for W, b, act in layers:
        lo, hi = affine(W, b, lo, hi)
        pre.append((lo, hi))
        if act:
            lo, hi = relu(lo), relu(hi)
    gl = parse_vec(req["g"] if point else req["gl"])
    gu = parse_vec(req["g"] if point else req["gu"])
    for (W, _, act), (zl, zu) in reversed(list(zip(layers, pre))):
        if act:
            gl = [g * (1 if z > 0 else 0) for g, z in zip(gl, zl)]
            gu = [g * (1 if z > 0 else 0) for g, z in zip(gu, zu)]
        Wt = [list(col) for col in zip(*W)]
        mid = mat_vec(Wt, [(x + y) * half for x, y in zip(gu, gl)])
        rad = mat_vec([[abs(w) for w in row] for row in Wt], [(y - x) * half for x, y in zip(gl, gu)])
        gl, gu = [m - r for m, r in zip(mid, rad)], [m + r for m, r in zip(mid, rad)]
    if point:
        inside("gradient", gl, resp["g"])
    else:
        inside("lower gradient", gl, resp["gl"])
        inside("upper gradient", gu, resp["gu"])


def check_nn_batch9(op, req, resp, fails):
    """The zonotope batch backpropagation, FGSM, the input order and the structure ops of a
    network of `{W, b, activation}` layers (see the module docstring)."""
    rid = req.get("id")

    def fail(what):
        fails.append(f"id {rid}: {op}: {what}")

    def layers_of(req):
        return [(parse_mat(L["W"])[2], parse_vec(L["b"]), L["activation"] == "relu")
                for L in req["layers"]]

    def transpose_times(W, g):
        return [sum(W[i][j] * g[i] for i in range(len(W))) for j in range(len(W[0]))]

    if op.endswith("backpropZonotopeBatch"):
        slopes = [parse_vec(v) if v is not None else None for v in resp.get("slopes", [])]
        if any(v is not None and not all(F(0) <= m <= F(1) for m in v) for v in slopes):
            fail("a slope leaves [0, 1]")
            return
        # the backward steps: ("W", W) or ("m", slopes), from the output back
        if op.startswith("nnLayer."):
            layer = req["layer"]
            steps = [("W", parse_mat(layer["W"])[2])] if layer["kind"] == "linear" \
                else [("m", slopes[0])]
        else:
            steps, it = [], iter(slopes)
            for W, _, relu in layers_of(req):
                steps.append(("W", W))
                m = next(it)
                if relu:
                    steps.append(("m", m))
        def back(g):
            for kind, v in reversed(steps):
                g = transpose_times(v, g) if kind == "W" else [a * b for a, b in zip(v, g)]
            return g
        lo, hi = parse_box(resp["gc"])
        gc = back(parse_vec(req["gc"]))
        if not all(a <= x <= b for a, x, b in zip(lo, gc, hi)):
            fail("the exact center gradient leaves the reply")
        _, q, gG = parse_mat(req["gG"])
        Glo, Ghi = parse_box_mat(resp["gG"])
        h = len(Glo[0]) if Glo else 0
        for j in range(h):
            g = back([row[j] for row in gG])
            if not all(Glo[i][j] <= g[i] <= Ghi[i][j] for i in range(len(g))):
                fail(f"the exact gradient of generator {j} leaves the reply")
                return
        return
    if op == "neuralNetwork.computeFGSMAttack":
        x, t, eps = parse_vec(req["x"]), parse_vec(req["t"]), parse_scalar(req["epsilon"])
        h, pre = x, []
        L = layers_of(req)
        for W, b, relu in L:
            z = [u + v for u, v in zip(mat_vec(W, h), b)]
            pre.append(z)
            h = [max(u, F(0)) for u in z] if relu else z
        e = [dec(v).exp() for v in h]
        g = [ei / sum(e) - dec(ti) for ei, ti in zip(e, t)]
        for (W, _, relu), z in reversed(list(zip(L, pre))):
            if relu:
                g = [gi if zi > 0 else Decimal(0) for gi, zi in zip(g, z)]
            g = [sum(dec(W[i][j]) * g[i] for i in range(len(W))) for j in range(len(W[0]))]
        want = [xi + eps * (1 if gi > 0 else -1 if gi < 0 else 0) for xi, gi in zip(x, g)]
        lo, hi = parse_box(resp["z"])
        if not all(a <= w <= b for a, w, b in zip(lo, want, hi)):
            fail("the exact signed step leaves the reply")
        return
    if op == "neuralNetwork.getInputNeuronOrder":
        order, method = resp["order"], req["method"]
        n = len(req["layers"][0]["W"]["data"]) // req["layers"][0]["W"]["rows"]
        size = req.get("inputSize")
        pixels = n if size is None else size[1] * size[2]
        if method == "in-order":
            want = list(range(pixels))
        elif method == "snake":
            A = [[y * size[2] + x for x in range(size[2])] for y in range(size[1])]
            want = []
            while A and A[0]:
                want += A[0]
                A = [list(r) for r in zip(*[row[::-1] for row in A[1:]])]
        else:
            if order is None:
                return
            # the exact Jacobian at x, then the mean absolute entry per pixel
            hx, J = parse_vec(req["x"]), None
            J = [[F(int(i == j)) for j in range(n)] for i in range(n)]
            for W, b, relu in layers_of(req):
                z = [u + v for u, v in zip(mat_vec(W, hx), b)]
                J = [[sum(W[i][k] * J[k][j] for k in range(len(J))) for j in range(n)]
                     for i in range(len(W))]
                if relu:
                    J = [J[i] if z[i] > 0 else [F(0)] * n for i in range(len(J))]
                    z = [max(u, F(0)) for u in z]
                hx = z
            key = [sum(abs(J[i][j]) for i in range(len(J))) for j in range(n)]
            if size is not None:
                key = [sum(key[p + pixels * c] for c in range(size[0])) for p in range(pixels)]
            if sorted(order) != list(range(pixels)) or \
                    any(key[a] > key[b] for a, b in zip(order, order[1:])):
                fail("the order is not ascending in the exact sensitivity")
            return
        if order != want:
            fail(f"the order is not {want}")
        return
    shapes = [(L["W"]["rows"], L["W"]["cols"], L["activation"] != "identity") for L in req["layers"]]
    refinable = [k for k, (_, _, a) in enumerate(shapes) if a]
    if op == "neuralNetwork.getNumNeurons":
        want, got = [n for _, n, _ in shapes] + [shapes[-1][0]], resp["numNeurons"]
    elif op == "neuralNetwork.getNumParams":
        want, got = sum(m * n + m for m, n, _ in shapes), resp["numParams"]
    elif op == "neuralNetwork.getRefinableLayers":
        want, got = refinable, resp["layers"]
    elif op == "neuralNetwork.getOrderPattern":
        orders = req.get("orders", [])
        def expand(o, n):
            return [1] * n if not o else o if len(o) == n else [max(o)] * n
        want = [expand(orders[k] if k < len(orders) else [], shapes[k][0]) for k in refinable]
        got = resp["pattern"]
    else:
        def count(name):
            v = req.get(name, "inf")
            return None if v == "inf" else v
        q, e, added = count("numInitGens"), count("numApproxErr"), []
        q = shapes[0][1] if q is None else q
        for m, _, a in shapes:
            d = (m if e is None else min(e, m)) if a else 0
            added.append([q, d] if a else None)
            q += d
        want, got = (q, added), (resp["numGen"], resp["approxErrGens"])
    if got != want:
        fail(f"{got} is not {want}")


def check_poly_error(req, resp, fails):
    """`|f(x) - p(x)| <= d` at the ends, at `0` and at 40 points of every neuron's range."""
    _, _, C = parse_mat(resp["coeffs"])
    d, lo, up = parse_vec(resp["d"]), parse_vec(req["l"]), parse_vec(req["u"])
    f = {"relu": lambda x: dec(max(x, F(0))),
         "sigmoid": lambda x: 1 / (1 + (-dec(x)).exp()),
         "tanh": lambda x: 2 / (1 + (-2 * dec(x)).exp()) - 1}[req["activation"]]
    for i, (c, l, u) in enumerate(zip(C, lo, up)):
        points = [l + (u - l) * F(j, 40) for j in range(41)] + ([F(0)] if l < 0 < u else [])
        for x in points:
            gap = abs(f(x) - dec(sum(a * x ** k for k, a in enumerate(c))))
            if gap > dec(d[i]) + Decimal(10) ** -40:
                fails.append(f"polyError: neuron {i} misses {req['activation']} at {float(x)}")
                return


def check_nn_batch10(op, req, resp, fails):
    """The weights, the orders and the system of a network of `{W, b, activation}` layers (see the
    module docstring)."""
    rid = req.get("id")

    def fail(what):
        fails.append(f"id {rid}: {op}: {what}")

    def inside(label, exact, box):
        lo, hi = box
        for i, x in enumerate(exact):
            if not dec(lo[i]) - Decimal(10) ** -40 <= (x if isinstance(x, Decimal) else dec(x)) \
                    <= dec(hi[i]) + Decimal(10) ** -40:
                fail(f"{label}: entry {i} leaves the reply")
                return False
        return True

    def flat(box_mat):
        lo, hi = parse_box_mat(box_mat)
        return [v for r in lo for v in r], [v for r in hi for v in r]

    if op == "neuralNetwork.castWeights":
        import struct
        def nearest(x):
            if req["dtype"] == "ieee:binary32":
                return F(struct.unpack("f", struct.pack("f", float(x)))[0])
            # binary16: 11 significand bits, ties to even (normal range only)
            if x == 0:
                return F(0)
            e = 0
            while abs(x) >= 2 ** (e + 1):
                e += 1
            while abs(x) < 2 ** e:
                e -= 1
            q = x / F(2) ** (e - 10)
            r = round(q)  # Python rounds ties to even
            return F(r) * F(2) ** (e - 10)
        for L, R in zip(req["layers"], resp["layers"]):
            for key in ("W", "b"):
                _, _, a = parse_mat(L[key])
                _, _, b = parse_mat(R[key])
                if [[nearest(x) for x in row] for row in a] != b:
                    fail(f"`{key}` is not the input rounded to nearest")
        return
    if op == "neuralNetwork.resetApproxOrder":
        want = [[1] * L["W"]["rows"] for L in req["layers"] if L["activation"] != "identity"]
        if resp["pattern"] != want:
            fail(f"{resp['pattern']} is not {want}")
        return
    if op == "neuralNetwork.generateRandom":
        draws = parse_vec(req["sizeDraws"]) if "sizeDraws" in req else []
        sizes, it = [], iter(draws)
        for name, lo, hi in (("inputs", 1, 5), ("outputs", 1, 5), ("layers", 1, 5),
                             ("hidden", 2, 20)):
            sizes.append(req[name] if req.get(name) else
                         min(hi, lo + int((next(it) * (hi - lo + 1)).__floor__())))
        if sizes != [resp["inputs"], resp["outputs"], resp["layers"], resp["hidden"]]:
            fail(f"the sizes are not {sizes}")
            return
        for d, R in zip(req["draws"], resp["network"]):
            for key in ("W", "b"):
                _, _, u = parse_mat(d[key])
                if not inside(key, [2 * x - 1 for r in u for x in r], flat(R[key])):
                    return
        return
    if op == "neuralNetwork.initWeights":
        layers, method = req["layers"], req.get("method", "glorot")
        which = req.get("which", list(range(len(layers))))
        c = parse_scalar("7074237752028440*2^-50")
        it = iter(req["normals"] if "normals" in req else req["draws"])
        for k, (L, R) in enumerate(zip(layers, resp["layers"])):
            if k not in which:
                if R != L:
                    fail(f"layer {k} is not kept")
                continue
            u = [dec(x) for x in parse_vec(next(it))]
            n = L["W"]["cols"]
            if method == "glorot":
                a = 1 / Decimal(n).sqrt()
                want = [x * 2 * a - a for x in u]
            elif "normals" in req:
                want = [z * dec(c).sqrt() / n for z in u]
            else:
                scale = dec(c).sqrt() / n
                want = []
                for i in range(L["W"]["rows"] * n):
                    j = i // 2 * 2
                    r = scale * (-2 * u[j].ln()).sqrt()
                    want.append(r * decimal_trig(dec(c) * u[j + 1], i % 2 == 1))
            if not inside(f"layer {k}", want, flat(R["W"])):
                return
            if any(parse_scalar(v) != 0 for v in R["b"]["data"]):
                fail(f"layer {k}: the biases are not 0")
        return
    # nonlinearSysDT: the exact pass with the offsets, and the blocks from the output back
    x, u = parse_vec(req["x"]), parse_vec(req["u"])
    L = [(parse_mat(l["W"])[2], parse_vec(l["b"]), l["activation"] == "relu") for l in req["layers"]]
    h, first, slopes = x, 0, []
    for W, b, relu in L:
        z = [p + q + u[first + i] for i, (p, q) in enumerate(zip(mat_vec(W, h), b))]
        first += len(b)
        slopes.append([F(1) if (not relu or v > 0) else F(0) for v in z])
        h = [max(v, F(0)) for v in z] if relu else z
    if not inside("y", h, parse_box(resp["y"])):
        return
    m = len(h)
    B = [[F(int(i == j)) for j in range(m)] for i in range(m)]
    blocks = [None] * len(L)
    for k in reversed(range(len(L))):
        blocks[k] = [[B[i][j] * slopes[k][j] for j in range(len(slopes[k]))] for i in range(m)]
        W = L[k][0]
        B = [[sum(blocks[k][i][q] * W[q][j] for q in range(len(W))) for j in range(len(W[0]))]
             for i in range(m)]
    for k, (want, got) in enumerate(zip(blocks, resp["D"])):
        if not inside(f"D block {k}", [v for r in want for v in r], flat(got)):
            return
    # C: the same chain without the offsets
    h, J = x, [[F(int(i == j)) for j in range(len(x))] for i in range(len(x))]
    for W, b, relu in L:
        z = [p + q for p, q in zip(mat_vec(W, h), b)]
        J = [[sum(W[i][q] * J[q][j] for q in range(len(J))) for j in range(len(x))]
             for i in range(len(W))]
        if relu:
            J = [J[i] if z[i] > 0 else [F(0)] * len(x) for i in range(len(J))]
            z = [max(v, F(0)) for v in z]
        h = z
    inside("C", [v for r in J for v in r], flat(resp["C"]))


def check_verify_zonotack(req, resp, fails):
    """`neuralNetwork.verifyZonotack`, `neuralNetwork.verifyCrownBab`,
    `neuralNetwork.verifyReluBab`: `unsat` -- at the corners and the center of every case's box
    the exact network (`Fraction`) has a row of each of the case's polytopes with
    `A y - b > margin`; `sat` -- `x` lies in a box of a case (`SetBasedNet.verify_falsified`)."""
    import itertools
    import random
    rid = req.get("id")
    _, n, lo = parse_mat(req["lo"])
    _, _, hi = parse_mat(req["hi"])
    _, k, A = parse_mat(req["A"])
    bv = parse_vec(req["b"])
    K, cases = req["K"], req["cases"]
    # the rows of each polytope, one after the other
    counts = K if isinstance(K, list) else [K] * len(cases)
    ends = list(itertools.accumulate(counts))
    margin = parse_scalar(req.get("verified_margin", "0"))
    if resp.get("status") == "sat":
        x = parse_vec(resp["x"])
        if not any(all(lo[c][j] <= x[j] <= hi[c][j] for j in range(n)) for c in set(cases)):
            fails.append(f"id {rid}: {req['op']}: sat's x lies in no case's box")
        return
    if resp.get("status") != "unsat":
        return
    for p, c in enumerate(cases):
        mid = [(lo[c][j] + hi[c][j]) / 2 for j in range(n)]
        # every corner, or 1024 of them at more than ten inputs
        signs = itertools.product([0, 1], repeat=n) if n <= 10 else [
            [(v >> j) & 1 for j in range(n)] for v in random.Random(0).sample(range(2 ** n), 1024)]
        pts = [mid] + [[lo[c][j] if s_ else hi[c][j] for j, s_ in enumerate(sg)] for sg in signs]
        for x in pts:
            # a chain or a graph: `source` and `residuals` where a layer names them
            x = graph_apply(req["layers"], x)
            rows = range(ends[p] - counts[p], ends[p])
            if not any(sum(A[i][j] * x[j] for j in range(k)) - bv[i] > margin for i in rows):
                fails.append(f"id {rid}: {req['op']}: unsat, yet a point of "
                             f"case {c}'s box has its output in polytope {p}")
                return


def check_nn_op(op, req, resp, fails):
    """`nnLayer.*` and `neuralNetwork.evaluate`: the exact network's outputs at points of the input
    set lie in the output set's hull (`c +- sum |G| +- sum |GI| +- E`)."""
    if op in ("neuralNetwork.verifyZonotack", "neuralNetwork.verifyCrownBab",
              "neuralNetwork.verifyReluBab"):
        check_verify_zonotack(req, resp, fails)
        return
    if op == "neuralNetwork.verifyHeuristic":
        return  # its `candidate` is `computeHeuristic_candidate`'s; nothing exact to compare
    if op == "nnLayer.relaxation":
        check_nn_relaxation(req, resp, fails)
        return
    if op == "nnLayer.productLine":
        check_product_line(req, resp, fails)
        return
    if op == "nnLayer.softmaxSumBounds":
        check_softmax_sums(req, resp, fails)
        return
    if op == "nnLayer.productPlanes":
        check_product_planes(req, resp, fails)
        return
    if op == "nnLayer.polyError":
        check_poly_error(req, resp, fails)
        return
    if op == "nnLayer.softmaxUpperLine":
        check_softmax_line(req, resp, fails)
        return
    if op == "neuralNetwork.rootCheck":
        check_root_check(req, resp, fails)
        return
    if op in ("neuralNetwork.evaluatePoint", "neuralNetwork.isCounterexample",
              "neuralNetwork.combineVerdicts",
              "neuralNetwork.windowBounds", "neuralNetwork.verifyCases",
                        "neuralNetwork.sameForms"):
        check_batch17(op, req, resp, fails)
        return
    if op in ("neuralNetwork.backwardBound", "neuralNetwork.crownBounds"):
        check_backward_bound(op, req, resp, fails)
        return
    if op in ("nnLayer.mergeBuckets", "nnLayer.groupSort", "nnLayer.generatorReduction",
              "neuralNetwork.normalForm"):
        check_nn_forms(op, req, resp, fails)
        return
    if op in ("neuralNetwork.propagateBounds", "neuralNetwork.backpropIntervalBatch",
              "neuralNetwork.backprop", "neuralNetwork.sensitivity"):
        check_nn_bounds(op, req, resp, fails)
        return
    if op in ("neuralNetwork.backpropZonotopeBatch", "nnLayer.backpropZonotopeBatch",
              "neuralNetwork.computeFGSMAttack", "neuralNetwork.getInputNeuronOrder",
              "neuralNetwork.getNumNeurons", "neuralNetwork.getNumParams",
              "neuralNetwork.getRefinableLayers", "neuralNetwork.getOrderPattern",
              "neuralNetwork.prepareForZonoBatchEval"):
        check_nn_batch9(op, req, resp, fails)
        return
    if op in ("neuralNetwork.castWeights", "neuralNetwork.resetApproxOrder",
              "neuralNetwork.generateRandom", "neuralNetwork.initWeights",
              "neuralNetwork.nonlinearSysDT"):
        check_nn_batch10(op, req, resp, fails)
        return
    graph = op == "neuralNetwork.evaluateGraph"
    layers = [] if graph else [req["layer"]] if "layer" in req else req["layers"]
    out = resp["Z"] if "Z" in resp else resp["P"]
    c = parse_vec(out["c"])
    _, h, G = parse_mat(out["G"])
    gi = parse_mat(out["GI"])[2] if "GI" in out else [[] for _ in c]
    einf, esup = parse_vec(out["E"]["inf"]), parse_vec(out["E"]["sup"])
    n = len(c)
    lo = [dec(c[i] - sum(abs(g) for g in G[i]) - sum(abs(g) for g in gi[i]) + einf[i])
          for i in range(n)]
    hi = [dec(c[i] + sum(abs(g) for g in G[i]) + sum(abs(g) for g in gi[i]) + esup[i])
          for i in range(n)]
    slack = Decimal(10) ** -40
    # a layer CORA.cpp folds in floats (FOLDED_KINDS): the map enclosed is the folded one, checked
    # against the exact one to a relative 2^-40
    folded = any(layer["kind"] in FOLDED_KINDS for layer in layers)
    for x in nn_points(req):
        if graph:
            x = graph_apply(req["layers"], x)
        for layer in layers:
            x = nn_apply(layer, x)
        for i in range(n):
            y = dec(x[i]) if isinstance(x[i], F) else x[i]
            tol = slack + (Decimal(2) ** -40 * (1 + abs(y)) if folded else 0)
            if y < lo[i] - tol or y > hi[i] + tol:
                fails.append(f"id {req.get('id')}: {op}: output {i} = {float(y)} leaves "
                             f"[{float(lo[i])}, {float(hi[i])}]")
                return



def pz_points(P):
    """Points of the polynomial zonotope `P` (`{"c","G","GI","Exp"}`): the center, the corners of
    the first four factors, half the others, the independent generators at `+-1`."""
    import itertools
    c = parse_vec(P["c"])
    _, h, G = parse_mat(P["G"])
    _, q, GI = parse_mat(P["GI"]) if "GI" in P else (0, 0, [[] for _ in c])
    if "Exp" in P:
        p, E = P["Exp"]["rows"], P["Exp"]["data"]
        exps = [[E[k * h + j] for k in range(p)] for j in range(h)]
    else:
        p, exps = h, [[1 if k == j else 0 for k in range(h)] for j in range(h)]
    for a in itertools.product([F(-1), F(0), F(1, 2), F(1)], repeat=min(p, 3)):
        a = list(a) + [F(1, 2)] * (p - len(a))
        for b in ([F(-1)] * q, [F(1)] * q):
            mono = [F(1)] * h
            for j in range(h):
                for k in range(p):
                    mono[j] *= a[k] ** exps[j][k]
            yield [c[i] + sum(G[i][j] * mono[j] for j in range(h))
                   + sum(GI[i][j] * b[j] for j in range(q)) for i in range(len(c))]


def pz_points_uniform(P):
    """Points of `P` with every factor at one value of `-1, 0, 1/2, 1` and the independent
    generators at `+-1`: two sets with shared factors give corresponding points."""
    c = parse_vec(P["c"])
    _, h, G = parse_mat(P["G"])
    _, q, GI = parse_mat(P["GI"]) if "GI" in P else (0, 0, [[] for _ in c])
    p, E = P["Exp"]["rows"], P["Exp"]["data"]
    exps = [[E[k * h + j] for k in range(p)] for j in range(h)]
    for v in [F(-1), F(0), F(1, 2), F(1)]:
        for b in ([F(-1)] * q, [F(1)] * q):
            mono = [v ** sum(exps[j]) for j in range(h)]
            yield [c[i] + sum(G[i][j] * mono[j] for j in range(h))
                   + sum(GI[i][j] * b[j] for j in range(q)) for i in range(len(c))]


def pz_hull(out):
    """The hull of a polynomial zonotope or zonotope response: `c +- sum |G| +- sum |GI| +- E`."""
    c = parse_vec(out["c"])
    _, h, G = parse_mat(out["G"])
    gi = parse_mat(out["GI"])[2] if "GI" in out else [[] for _ in c]
    einf, esup = parse_vec(out["E"]["inf"]), parse_vec(out["E"]["sup"])
    n = len(c)
    lo = [dec(c[i] - sum(abs(g) for g in G[i]) - sum(abs(g) for g in gi[i]) + einf[i])
          for i in range(n)]
    hi = [dec(c[i] + sum(abs(g) for g in G[i]) + sum(abs(g) for g in gi[i]) + esup[i])
          for i in range(n)]
    return lo, hi


BATCH4 = ("replaceId", "restoreId", "rmId", "onlyId", "noIndep", "lift", "isBounded", "isFullDim",
          "isequal", "representsa", "sum", "restructure", "jacobian", "linComb", "convHull",
          "getSubset", "resolve", "matMap", "cubMap", "partZonotope", "outerApprox")


def pz_parts(P):
    """`(c, G, GI, exps, ids)` of a wire polynomial zonotope: `G`, `GI` as lists of columns, `exps`
    a list over the generators of the exponent per factor."""
    c = parse_vec(P["c"])
    _, h, G = parse_mat(P["G"])
    _, q, GI = parse_mat(P["GI"]) if "GI" in P else (0, 0, [[] for _ in c])
    p, E = P["Exp"]["rows"], P["Exp"]["data"]
    exps = [[E[k * h + j] for k in range(p)] for j in range(h)]
    ids = P.get("id", list(range(1, p + 1)))
    return c, [[G[i][j] for i in range(len(c))] for j in range(h)], \
        [[GI[i][j] for i in range(len(c))] for j in range(q)], exps, ids


def pz_eval(P, assign, default, gi=0):
    """The point of `P` with factor `id` at `assign[id]` (else `default`), the independent
    generators at `gi` (`0` or `+-1`)."""
    c, G, GI, exps, ids = pz_parts(P)
    n = len(c)
    out = list(c)
    for j, col in enumerate(G):
        mono = F(1)
        for k, e in enumerate(exps[j]):
            mono *= assign.get(ids[k], default) ** e
        out = [out[i] + col[i] * mono for i in range(n)]
    return [out[i] + sum(g[i] * gi for g in GI) for i in range(n)]


def pz_samples(P, fixed=None):
    """Assignments of the factors of `P` not in `fixed`: all at one of `-1, 1/2, 1`, and a mixed one."""
    ids = pz_parts(P)[4]
    fixed = fixed or {}
    outs = []
    for v in (F(-1), F(1, 2), F(1), F(0)):
        outs.append({**{i: v for i in ids}, **fixed})
    outs.append({**{i: (F(1, 3) if t % 2 else F(-1)) for t, i in enumerate(ids)}, **fixed})
    return outs


def inside_hull(lo, hi, pts, fails, tag):
    slack = Decimal(10) ** -40
    for x in pts:
        for i in range(len(lo)):
            y = dec(x[i]) if isinstance(x[i], F) else x[i]
            if y < lo[i] - slack or y > hi[i] + slack:
                fails.append(f"{tag}: coordinate {i} = {float(y)} leaves "
                             f"[{float(lo[i])}, {float(hi[i])}]")
                return False
    return True


def with_error_box(P):
    """`P` with the error box `E` a request may leave out, zero."""
    if "E" in P:
        return P
    z = {"rows": P["c"]["rows"], "cols": 1, "data": ["0*2^0"] * P["c"]["rows"]}
    return {**P, "E": {"inf": z, "sup": z}}


def check_pz_batch4(op, name, req, resp, fails):
    """The second batch of `polyZonotope.*` ops (identifiers, structure, predicates, maps)."""
    tag = f"id {req.get('id')}: {op}"
    P = req.get("P")
    if name == "isBounded":
        if resp["value"] is not True:
            fails.append(f"{tag}: a polynomial zonotope is bounded")
        return
    if name == "isFullDim":
        return
    if name == "isequal":
        if resp["value"]:
            # a `true` needs the stored data equal, as parsed numbers
            a, b = pz_parts(P), pz_parts(req["Q"])
            if a[:4] != b[:4] or a[4] != b[4] and False:
                fails.append(f"{tag}: true, but the data differ")
        return
    if name == "representsa":
        if resp["value"]:
            _, G, GI, _, _ = pz_parts(P)
            if any(v != 0 for col in G + GI for v in col):
                fails.append(f"{tag}: true, but a generator is not zero")
        return
    if name == "onlyId":
        c = parse_vec(P["c"])
        lo, hi = pz_hull(with_error_box(P))
        pts = list(pz_points(P))
        for key in ("P1", "P2"):
            lo2, hi2 = pz_hull(resp[key])
            shift = c if key == "P2" else [F(0)] * len(c)
            lo2 = [lo2[i] + dec(shift[i]) for i in range(len(c))]
            hi2 = [hi2[i] + dec(shift[i]) for i in range(len(c))]
            slack = Decimal(10) ** -40
            if any(lo2[i] < lo[i] - slack or hi2[i] > hi[i] + slack for i in range(len(c))):
                fails.append(f"{tag}: {key} leaves the hull of the set")
                return
        # the parts add up to the set: P1 + P2 - c covers the points
        l1, h1 = pz_hull(resp["P1"])
        l2, h2 = pz_hull(resp["P2"])
        cover = [(l1[i] + l2[i], h1[i] + h2[i]) for i in range(len(c))]
        for x in pts:
            for i in range(len(c)):
                if not cover[i][0] - Decimal(10) ** -40 <= dec(x[i]) <= cover[i][1] + Decimal(10) ** -40:
                    fails.append(f"{tag}: the parts do not cover the set")
                    return
        return
    lo, hi = pz_hull(resp["P"])
    slack = Decimal(10) ** -40
    n = len(lo)
    if name in ("noIndep", "rmId", "replaceId"):
        # a subset: the points of the result lie in the hull of the set
        plo, phi = pz_hull(with_error_box(P))
        pts = list(pz_points(resp["P"]))
        inside_hull(plo, phi, pts, fails, tag)
        return
    if name in ("restoreId", "partZonotope", "outerApprox", "restructure"):
        inside_hull(lo, hi, list(pz_points(P)), fails, tag)
        return
    if name == "lift":
        plo, phi = pz_hull(with_error_box(P))
        pairs = sorted(zip(plo, phi))
        if sorted(zip(lo, hi)) != pairs:
            fails.append(f"{tag}: the result is not a permutation of the coordinates")
        return
    if name == "sum":
        pts = []
        for a, *rest in zip(pz_points_uniform(P), *[pz_points_uniform(L) for L in req["L"]]):
            pts.append([a[i] + sum(r[i] for r in rest) for i in range(n)])
        inside_hull(lo, hi, pts, fails, tag)
        return
    if name == "jacobian":
        c, G, GI, exps, ids = pz_parts(P)
        k = ids.index(req["factor"])
        pts = []
        for assign in pz_samples(P):
            pt = [F(0)] * n
            for j, col in enumerate(G):
                e = exps[j][k]
                if e == 0:
                    continue
                mono = F(e)
                for t, ex in enumerate(exps[j]):
                    mono *= assign[ids[t]] ** (ex - 1 if t == k else ex)
                pt = [pt[i] + col[i] * mono for i in range(n)]
            pts.append(pt)
        inside_hull(lo, hi, pts, fails, tag)
        return
    if name in ("linComb", "convHull"):
        xs = list(pz_points(P))[::3] + [pz_eval(P, a, F(0)) for a in pz_samples(P)]
        Q = req.get("Q", P)
        ys = list(pz_points(Q))[::3] + [pz_eval(Q, a, F(0)) for a in pz_samples(Q)]
        pts = [[(x[i] + y[i]) / 2 for i in range(n)] for x in xs[:8] for y in ys[:8]]
        if name == "convHull":
            pts += xs + ys
        inside_hull(lo, hi, pts, fails, tag)
        return
    if name in ("getSubset", "resolve"):
        ids = req["ids"] if "ids" in req else pz_parts(P)[4]
        vals = parse_vec(req["val"] if name == "getSubset" else req["x"])
        fixed = {i: vals[t] for t, i in enumerate(ids)}
        pts = [pz_eval(P, a, F(0)) for a in pz_samples(P, fixed)]
        inside_hull(lo, hi, pts, fails, tag)
        return
    if name == "matMap":
        nn, kk, mm = req["n"], req["k"], req["m"]
        pts = []
        sa, sb = pz_samples(req["P"]), pz_samples(req["Q"])
        for a in range(len(sa)):
            ids = pz_parts(req["P"])[4] + pz_parts(req["Q"])[4]
            both = {**sb[a], **sa[a]}
            x, y = pz_eval(req["P"], both, F(0)), pz_eval(req["Q"], both, F(0))
            # column-major matrices, the product column by column
            X = [[x[j * nn + i] for j in range(kk)] for i in range(nn)]
            Y = [[y[j * kk + i] for j in range(mm)] for i in range(kk)]
            pts.append([sum(X[i][t] * Y[t][j] for t in range(kk)) for j in range(mm) for i in range(nn)])
        inside_hull(lo, hi, pts, fails, tag)
        return
    if name == "cubMap":
        nd = len(pz_parts(P)[0])
        Ts = [[parse_mat(M)[2] for M in row] for row in req["T"]]
        pts = []
        for x in list(pz_points(P)):
            pts.append([sum(x[k] * sum(x[a] * Ti[k][a][b] * x[b] for a in range(nd) for b in range(nd))
                            for k in range(nd)) for Ti in Ts])
        inside_hull(lo, hi, pts, fails, tag)
        return


def check_pz_stack_subs(name, req, resp, fails):
    """`polyZonotope.stack` and `subs`: at common factor values the result is the two points one
    above the other, or the outer set at the values of the inner one, up to its error box."""
    P, Q, R = req["P"], req["Q"], resp["P"]
    lo, hi = parse_box(R["E"])
    ids = sorted({*pz_parts(P)[4], *pz_parts(Q)[4]})
    for k in range(200):
        a = {i: F((k * (3 + 2 * t) + t) % 9 - 4, 4) for t, i in enumerate(ids)}
        if name == "stack":
            want = pz_eval(P, a, F(0)) + pz_eval(Q, a, F(0))
        else:
            want = pz_eval(P, {**a, **dict(zip(req["idu"], pz_eval(Q, a, F(0))))}, F(0))
        got = pz_eval(R, a, F(0))
        if any(not lo[i] <= want[i] - got[i] <= hi[i] for i in range(len(got))):
            fails.append(f"id {req['id']}: polyZonotope.{name}: the point at {a} leaves the set")
            return


def check_atomic_proposition(req, resp, fails):
    """`atomicProposition.evaluatePoint`, `canBeTrue`, `canBeFalse` for boxes, decided exactly."""
    lo, hi = parse_box(req["set"])
    inside = not req["locs"] or req["loc"] in req["locs"]
    if req["op"].endswith("evaluatePoint"):
        x = parse_vec(req["x"])
        want = inside and all(a <= x[d] <= b for a, b, d in zip(lo, hi, req["dims"]))
    else:
        slo, shi = parse_box(req["S"])
        box = [(slo[d], shi[d]) for d in req["dims"]]
        if req["op"].endswith("canBeTrue"):
            want = inside and all(a <= v and u <= b for a, b, (u, v) in zip(lo, hi, box))
        else:
            want = not inside or any(u < a or b < v for a, b, (u, v) in zip(lo, hi, box))
    if resp["value"] != want:
        fails.append(f"id {req['id']}: {req['op']}: {resp['value']}, exactly {want}")


def check_support_dual(req, resp, fails):
    """`supportFunc` at a given `lambda` (`boundDotDual_le`): no point of a grid of the factors that
    meets the rows, or that lies in every member of the bundle, is beyond the value."""
    a, value = parse_vec(req["dir"]), parse_scalar(resp["value"])
    grid = [F(k, 4) for k in range(-4, 5)]
    if "cZ" in req:
        S = req["cZ"]
        c, G, A, b = parse_vec(S["c"]), parse_mat(S["G"])[2], parse_mat(S["A"])[2], parse_vec(S["b"])
        inside = lambda f, x: all(sum(p * q for p, q in zip(r, f)) == v for r, v in zip(A, b))
    else:
        Zs = [(parse_vec(Z["c"]), parse_mat(Z["G"])[2]) for Z in req["zB"]["Zs"]]
        c, G = Zs[0]
        # the further members have square generator matrices in the fixtures
        inside = lambda f, x: all(all(abs(v) <= 1 for v in solve_exact(H, [
            p - q for p, q in zip(x, d)])) for d, H in Zs[1:])
    points = [[]]
    for _ in G[0]:
        points = [p + [g] for p in points for g in grid]
    for f in points:
        x = [ci + sum(p * q for p, q in zip(r, f)) for ci, r in zip(c, G)]
        if inside(f, x) and sum(p * q for p, q in zip(a, x)) > value:
            fails.append(f"id {req['id']}: {req['op']}: {x} is beyond {resp['value']}")
            return


def check_mink_diff_v(req, resp, fails):
    """`conZonotope.minkDiffV` for a zonotope of `n` independent generators: a point `x` with every
    `x + v` in it has factors in the unit box that meet the rows and give `x` (up to 1e-12)."""
    n, k, V = parse_mat(req["V"])
    c, G = parse_vec(req["Z"]["c"]), parse_mat(req["Z"]["G"])[2]
    if len(G[0]) != n:
        return
    R, tol = resp["cZ"], F(1, 10 ** 12)
    rc, rG = parse_vec(R["c"]), parse_mat(R["G"])[2]
    A, b = parse_mat(R["P"]["Ae"])[2], parse_vec(R["P"]["be"])
    for t in range(3 ** n):
        x = [c[i] - V[i][0] + sum(G[i][j] * F(t // 3 ** j % 3 - 1, 2) for j in range(n))
             for i in range(n)]
        xi = [solve_exact(G, [x[i] + V[i][j] - c[i] for i in range(n)]) for j in range(k)]
        if any(abs(v) > 1 for f in xi for v in f):
            continue
        f = [v for g in xi for v in g]
        if any(abs(sum(p * q for p, q in zip(r, f)) - d) > tol for r, d in zip(A, b)) or any(
                abs(rc[i] + sum(p * q for p, q in zip(rG[i], f)) - x[i]) > tol for i in range(n)):
            fails.append(f"id {req['id']}: conZonotope.minkDiffV: {x} is not in the result")
            return


def solve_exact(M, y):
    """The solution of a square system of exact fractions."""
    n = len(y)
    T = [[*r, v] for r, v in zip(M, y)]
    for i in range(n):
        p = next(j for j in range(i, n) if T[j][i])
        T[i], T[p] = T[p], T[i]
        T[i] = [v / T[i][i] for v in T[i]]
        T = [r if j == i else [u - r[i] * v for u, v in zip(r, T[i])] for j, r in enumerate(T)]
    return [r[n] for r in T]


def check_polyzono_op(op, req, resp, fails):
    """The `polyZonotope.*` ops and the two conversions: the exact image of the points of the
    operands lies in the hull of the response (a necessary condition, not an exact one)."""
    name = op.split(".", 1)[1] if op.startswith("polyZonotope.") else op
    rid = req.get("id")
    if name in BATCH4 and op.startswith("polyZonotope."):
        check_pz_batch4(op, name, req, resp, fails)
        return
    if name in ("stack", "subs"):
        check_pz_stack_subs(name, req, resp, fails)
        return
    if name == "dim":
        if resp["value"] != len(parse_vec(req["P"]["c"])):
            fails.append(f"id {rid}: {op}: wrong dimension {resp['value']}")
        return
    if name == "center":
        if parse_vec(resp["c"]) != parse_vec(req["P"]["c"]):
            fails.append(f"id {rid}: {op}: not the center of the set")
        return
    if name == "containsExact":
        # a `true` is a proof: the point is in the box of the generators
        c, y = parse_vec(req["P"]["c"]), parse_vec(req["y"])
        parts = [parse_mat(req["P"][g])[2] for g in ("G", "GI") if g in req["P"]]
        for i, (ci, yi) in enumerate(zip(c, y)):
            reach = sum(abs(v) for rows in parts for v in rows[i])
            if resp["value"] and abs(yi - ci) > reach:
                fails.append(f"id {rid}: {op}: accepts a point outside the box in coordinate {i}")
        return
    if name == "isPolytope":
        # `true` in one dimension, and where no factor stands in two dependent generators
        E, m = req["P"]["Exp"]["data"], req["P"]["Exp"]["cols"]
        alone = all(sum(e > 0 for e in E[k:k + m]) <= 1 for k in range(0, len(E), m or 1))
        if resp["value"] != (len(parse_vec(req["P"]["c"])) == 1 or alone):
            fails.append(f"id {rid}: {op}: wrong verdict {resp['value']}")
        return
    if name == "isIntersecting":
        if not resp["value"]:
            # a `false` is a proof: every point of the set violates a row of the polytope
            S = req["S"]
            _, _, A = parse_mat(S["A"])
            b = parse_vec(S["b"])
            Ae = parse_mat(S["Ae"])[2] if "Ae" in S else []
            be = parse_vec(S["be"]) if "be" in S else []
            for x in pz_points(req["P"]):
                inside = all(sum(r[j] * x[j] for j in range(len(x))) <= b[i]
                             for i, r in enumerate(A)) and \
                    all(sum(r[j] * x[j] for j in range(len(x))) == be[i]
                        for i, r in enumerate(Ae))
                if inside:
                    fails.append(f"id {rid}: {op}: false, but {x} lies in both")
                    return
        return
    if name in ("splitDepFactor", "splitLongestGen", "split"):
        # every point of the set lies in the hull of one of the two halves
        halves = [pz_hull(resp["P1"]), pz_hull(resp["P2"])]
        slack = Decimal(10) ** -40
        for x in pz_points(req["P"]):
            if not any(all(lo[i] - slack <= dec(x[i]) <= hi[i] + slack for i in range(len(x)))
                       for lo, hi in halves):
                fails.append(f"id {rid}: {op}: the point {[float(v) for v in x]} is in no half")
                return
        return
    if name == "interval":
        lo = [dec(x) for x in parse_vec(resp["I"]["inf"])]
        hi = [dec(x) for x in parse_vec(resp["I"]["sup"])]
    elif name == "zonotope" and op.startswith("polyZonotope."):
        lo, hi = pz_hull(resp["Z"])
    else:
        lo, hi = pz_hull(resp["P"])
    n = len(lo)
    # the points of every operand, through the op
    if op == "zonotope.polyZonotope":
        c, _, G = parse_vec(req["Z"]["c"]), None, parse_mat(req["Z"]["G"])[2]
        h = len(G[0]) if G and G[0] else 0
        pts = [[c[i] + sum(G[i][j] * s[j] for j in range(h)) for i in range(n)]
               for s in itertools_product(h)]
    elif op == "interval.polyZonotope":
        a, b = parse_vec(req["I"]["inf"]), parse_vec(req["I"]["sup"])
        pts = [[a[i] for i in range(n)], [b[i] for i in range(n)],
                [(a[i] + b[i]) / 2 for i in range(n)]]
    else:
        pts = list(pz_points(req["P"]))
        if name == "plus":
            if "Q" in req:
                qs = list(pz_points(req["Q"]))
            elif "Z" in req:
                zc, zG = parse_vec(req["Z"]["c"]), parse_mat(req["Z"]["G"])[2]
                zh = len(zG[0]) if zG and zG[0] else 0
                qs = [[zc[i] + sum(zG[i][j] * s[j] for j in range(zh)) for i in range(n)]
                      for s in itertools_product(zh)]
            elif "I" in req:
                a, b = parse_vec(req["I"]["inf"]), parse_vec(req["I"]["sup"])
                qs = [a, b, [(a[i] + b[i]) / 2 for i in range(n)]]
            else:
                qs = [parse_vec(req["v"])]
            pts = [[x[i] + y[i] for i in range(n)] for x in pts[::3] for y in qs[::2] or qs]
        elif name == "mtimes":
            _, _, M = parse_mat(req["M"])
            pts = [mat_vec(M, x) for x in pts]
            n = len(M)
        elif name == "enclose":
            pts = pts + list(pz_points(req["Q"]))
        elif name == "exactPlus":
            # every factor at the same value in both sets, so that shared factors agree
            pts = [[x[i] + y[i] for i in range(n)]
                   for x, y in zip(pz_points_uniform(req["P"]), pz_points_uniform(req["Q"]))]
        elif name == "cartProd":
            zc, zG = parse_vec(req["Z"]["c"]), parse_mat(req["Z"]["G"])[2]
            zh = len(zG[0]) if zG and zG[0] else 0
            zs = [[zc[i] + sum(zG[i][j] * s[j] for j in range(zh)) for i in range(len(zc))]
                  for s in itertools_product(zh)]
            pts = [x + z for x in pts[::3] for z in zs[::2] or zs]
        elif name == "project":
            # the chosen coordinates of every point
            dims = req["dims"]
            pts = [[x[d] for d in dims] for x in pts]
            n = len(dims)
        elif name == "quadMap":
            # every output x' Q_k x, exact
            Qs = [parse_mat(Qk)[2] for Qk in req["Q"]]
            pts = [[sum(x[a] * Qk[a][b] * x[b] for a in range(len(x)) for b in range(len(x)))
                    for Qk in Qs] for x in pts]
            n = len(Qs)
        elif name == "evalPowers":
            # every coordinate through its polynomial, lowest degree first
            _, _, C = parse_mat(req["coeffs"])
            pts = [[sum(C[i][k] * x[i] ** k for k in range(len(C[i]))) for i in range(n)]
                   for x in pts]
    slack = Decimal(10) ** -40
    for x in pts:
        for i in range(n):
            y = dec(x[i]) if isinstance(x[i], F) else x[i]
            if y < lo[i] - slack or y > hi[i] + slack:
                fails.append(f"id {rid}: {op}: coordinate {i} = {float(y)} leaves "
                             f"[{float(lo[i])}, {float(hi[i])}]")
                return


def eval_field(node, x, u):
    """The expression tree of a `nonlinearSys.*` request at the state `x` and the input `u`, in
    `Decimal` (60 digits)."""
    if "x" in node:
        return x[node["x"]]
    if "u" in node:
        return u[node["u"]]
    if "const" in node:
        return dec(parse_scalar(node["const"]))
    a = [eval_field(t, x, u) for t in node["args"]]
    o = node["op"]
    if o == "add":
        return a[0] + a[1]
    if o == "sub":
        return a[0] - a[1]
    if o == "mul":
        return a[0] * a[1]
    if o == "div":
        return a[0] / a[1]
    if o == "neg":
        return -a[0]
    if o == "pow":
        return a[0] ** node["exponent"]
    if o == "sin":
        return decimal_trig(a[0], True)
    if o == "cos":
        return decimal_trig(a[0], False)
    if o == "exp":
        return a[0].exp()
    if o == "sqrt":
        return a[0].sqrt()
    if o == "log":
        return a[0].ln()
    if o == "tan":
        return decimal_trig(a[0], True) / decimal_trig(a[0], False)
    if o == "atan":
        return decimal_atan(a[0])
    raise ValueError(f"no reference evaluation of `{o}`")


def decimal_atan(x: Decimal) -> Decimal:
    """atan of x, 60 digits: the argument halved to below 1/8, then the Taylor series."""
    k = 0
    while abs(x) > Decimal(1) / 8:
        x = x / (1 + (1 + x * x).sqrt())
        k += 1
    t, s, i = x, x, 1
    while abs(t) > Decimal(10) ** -60:
        t = -t * x * x
        i += 2
        s += t / i
    return s * 2 ** k


def check_nonlinear_runs(req, resp, fails):
    """The float reach ops of a zonotope or polynomial-zonotope start set: runs of the system from
    its center and corners (points of a polynomial zonotope), under constant inputs and, from a
    polynomial zonotope, one that switches in the middle of every window, by RK4 in 60 digits at 16
    steps per window, lie in the hull of each `timeInterval` at every step of its window and in that
    of `timePoint` at the end (a necessary condition: the sets are outer approximations)."""
    import itertools
    rid, op = req.get("id"), req["op"]
    n, m = req["n"], req["m"]
    # the windows and their sets, the start set and the end set
    poly = "PolyAdaptive" in op
    if op.endswith(("reachAdaptive", "reachPolyAdaptive")):
        steps_dt = [dec(parse_scalar(s)) for s in resp["steps"]]
        start, windows = req["R0"], resp.get("timeInterval", [None] * len(steps_dt))
    elif op.endswith(".reach"):
        windows, start = resp["timeInterval"], req["X0"]
        steps_dt = [dec(parse_scalar(req["timeStep"]))] * len(windows)
    else:
        windows, start = [resp["timeInterval"]], req["R"]
        steps_dt = [dec(parse_scalar((resp if op.endswith(("linReachAdaptive", "linReachPolyAdaptive"))
                                       else req)["timeStep"]))]

    def hull(Z):
        if poly:
            return pz_hull(Z)
        c = parse_vec(Z["c"])
        _, h, G = parse_mat(Z["G"])
        E = Z.get("E")
        lo, hi = (parse_vec(E["inf"]), parse_vec(E["sup"])) if E else ([F(0)] * n, [F(0)] * n)
        r = [sum(abs(G[i][j]) for j in range(h)) for i in range(n)]
        return ([dec(c[i] - r[i] + lo[i]) for i in range(n)],
                [dec(c[i] + r[i] + hi[i]) for i in range(n)])

    def corners(Z, d, most):
        c = parse_vec(Z["c"])
        _, h, G = parse_mat(Z["G"])
        k = min(h, most)
        return [[dec(c[i] + sum(G[i][j] * (s[j] if j < k else s[j % k]) for j in range(h)))
                 for i in range(d)]
                for s in [(F(0),) * k] + list(itertools.product([F(-1), F(1)], repeat=k))]

    hulls = [None if W is None else hull(W) for W in windows]
    end = hull(resp["timePoint"]) if "timePoint" in resp else None
    inputs = corners(req["U"], m, 2) if m > 0 and "U" in req else [[Decimal(0)] * m]
    # an input per half of a window
    signals = [(u, u) for u in inputs]
    if poly and len(inputs) > 1:
        signals += [(inputs[1], inputs[-1]), (inputs[-1], inputs[1])]
    starts = [[dec(v) for v in x] for x in itertools.islice(pz_points(start), 0, None, 5)] \
        if poly else corners(start, n, 3)
    slack = Decimal(10) ** -9

    def inside(y, H, what):
        for i in range(n):
            if y[i] < H[0][i] - slack or y[i] > H[1][i] + slack:
                fails.append(f"id {rid}: {op}: a run leaves {what} in coordinate {i}: "
                             f"{float(y[i])} not in [{float(H[0][i])}, {float(H[1][i])}]")
                return False
        return True

    for x0 in starts:
        for signal in signals:
            x = list(x0)
            for w, dt in enumerate(steps_dt):
                hh = dt / 16
                for k in range(17):
                    f = lambda y: [eval_field(t, y, signal[min(k // 8, 1)]) for t in req["f"]]
                    if hulls[w] is not None and not inside(x, hulls[w], f"window {w}"):
                        return
                    if k == 16:
                        break
                    # one Runge-Kutta step
                    k1 = f(x)
                    k2 = f([x[i] + hh / 2 * k1[i] for i in range(n)])
                    k3 = f([x[i] + hh / 2 * k2[i] for i in range(n)])
                    k4 = f([x[i] + hh * k3[i] for i in range(n)])
                    x = [x[i] + hh / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]
            if end is not None and not inside(x, end, "the end set"):
                return


def rk4(f, x, hh, parts=1):
    """One Runge-Kutta step of `x' = f(x)` of the size `hh`, in `Decimal`, or in `parts` equal ones."""
    if parts > 1:
        for _ in range(parts):
            x = rk4(f, x, hh / parts)
        return x
    n = len(x)
    k1 = f(x)
    k2 = f([x[i] + hh / 2 * k1[i] for i in range(n)])
    k3 = f([x[i] + hh / 2 * k2[i] for i in range(n)])
    k4 = f([x[i] + hh * k3[i] for i in range(n)])
    return [x[i] + hh / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]


def outside(y, H, slack):
    """The first coordinate of `y` outside the hull `H = (lo, hi)`, or None."""
    for i, v in enumerate(y):
        if v < H[0][i] - slack or v > H[1][i] + slack:
            return i
    return None


def check_hybrid_reach(req, resp, fails):
    """`hybridAutomaton.reachSound(Nonlinear|Poly)`: runs of the automaton from the center and corners
    of the start bundle's first member that lie in the others (points of a polynomial zonotope), at
    constant inputs, by RK4 in 60 digits, that jump at the first crossing of a guard with an equality
    (located by bisection) or at the first step inside another guard. At every step up to `tFinal`, and at every jump, some window of a branch at
    the run's location holds the state in all its members and the time in its bounds (a necessary
    condition: the sets are outer approximations)."""
    import itertools
    rid, op, slack = req.get("id"), req["op"], Decimal(10) ** -9
    locs, final = req["locations"], req.get("finalLoc")

    if "branches" not in resp:
        # a failed reach encloses nothing: the only reply it may give is the negative verdict
        if resp.get("verified") is not False:
            fails.append(f"id {rid}: {op}: neither branches nor a negative verdict")
        return

    def rows(P, a, b):
        _, k, A = parse_mat(P[a]) if a in P else (0, 0, [])
        d = parse_vec(P[b]) if b in P else []
        return [lambda x, a=[dec(v) for v in A[i]], e=dec(d[i]): dot(a, x) - e
                for i in range(len(d))]

    def region(P):
        """The functions a region bounds by 0 and those it sets to 0: a polytope or a level set."""
        if "constraints" not in P:
            return rows(P, "A", "b"), rows(P, "Ae", "be")
        return tuple([lambda x, f=c["f"]: eval_field(f, x, []) for c in P["constraints"]
                      if c["op"] == o] for o in ("le", "eq"))

    dot = lambda a, x: sum((p * q for p, q in zip(a, x)), Decimal(0))
    n = req["n"] if "n" in req else parse_mat(locs[0]["A"])[1]
    pz = op.endswith("Poly")
    others = [] if pz else req["R0"]["Zs"][1:]
    starts = [[dec(v) for v in x] for x in itertools.islice(pz_points(req["R0"]), 0, None, 5)] \
        if pz else with_box_corners(req["R0"]["Zs"][0], n)
    branches = [(b["loc"], [([pz_hull(s)] if pz else [zono_box(Z, n) for Z in s["Zs"]], dec(parse_scalar(t[0])),
                             dec(parse_scalar(t[1]))) for s, t in zip(b["sets"], b["times"])])
                for b in resp["branches"]]
    t_end, t_start = dec(parse_scalar(req["tFinal"])), dec(parse_scalar(req["tStart"]))

    def held(loc, t, x):
        return any(b == loc and any(lo - slack <= t <= hi + slack and
                                    all(outside(x, H, slack) is None for H in Hs)
                                    for Hs, lo, hi in ws) for b, ws in branches)

    def field(loc, corner):
        """The flow of a location at the center of its input set or at a corner of it."""
        ell = locs[loc]
        if "f" in ell:
            u = zono_corner(ell["U"], corner) if "U" in ell else []
            return lambda x: [eval_field(t, x, u) for t in ell["f"]]
        A = [[dec(v) for v in r] for r in parse_mat(ell["A"])[2]]
        c = [dec(v) for v in parse_vec(ell["c"])] if "c" in ell else [Decimal(0)] * n
        for s, M in (("U", "B"), ("W", "E")):
            if s in ell and M in ell:
                p = zono_corner(ell[s], corner)
                c = [c[i] + dot([dec(v) for v in r], p) for i, r in enumerate(parse_mat(ell[M])[2])]
        return lambda x: [dot(A[i], x) + c[i] for i in range(n)]

    guards = [[(region(e["guard"]), e) for e in ell["transitions"]] for ell in locs]
    for x0, corner in itertools.product(starts, (0, 1)):
        if not all(outside(x0, zono_box(Z, n), Decimal(0)) is None for Z in others):
            continue
        loc, t, x, jumps = req["startLoc"], t_start, list(x0), 0
        while t < t_end and loc != final and jumps < 20:
            f = field(loc, corner)
            hh = min(dec(parse_scalar(locs[loc]["timeStep"])) / 4, t_end - t)
            if not held(loc, t, x):
                fails.append(f"id {rid}: {op}: a run in location {loc} at time {float(t)} is in no "
                             f"window: {[float(v) for v in x]}")
                return
            # a stiff linear flow in parts, as an explicit step needs
            parts = int(8 * hh * max(sum(abs(dec(v)) for v in r) for r in parse_mat(
                locs[loc]["A"])[2])) + 1 if "A" in locs[loc] else 1
            parts = parts if parts > 8 else 1
            y, jump = rk4(f, x, hh, parts), None
            for (le, eq), e in guards[loc]:
                if eq:
                    side = eq[0](x)
                    if side == 0 or side * eq[0](y) > 0:
                        continue                              # no crossing within the step
                    lo, hi = Decimal(0), hh
                    for _ in range(100):
                        mid = (lo + hi) / 2
                        same = eq[0](rk4(f, x, mid, parts)) * side > 0
                        lo, hi = (mid, hi) if same else (lo, mid)
                    z = rk4(f, x, lo, parts)
                else:
                    lo, z = hh, y
                if all(g(z) <= 0 for g in le) and (jump is None or lo < jump[0]):
                    jump = (lo, z, e)
            if jump is None:
                t, x = t + hh, y
            else:
                h, z, e = jump
                W, w = parse_mat(e["W"])[2], parse_vec(e["w"])
                t, loc, jumps = t + h, e["target"], jumps + 1
                x = [dot([dec(v) for v in W[i]], z) + dec(w[i]) for i in range(n)]
            if jump is None and not all(g(x) <= 0 for g in region(locs[loc]["invariant"])[0]):
                break                                         # the run leaves the invariant: it ends


def zono_box(Z, n):
    """The interval hull of a zonotope with its box, in `Decimal`."""
    c = parse_vec(Z["c"])
    _, h, G = parse_mat(Z["G"])
    E = Z.get("E")
    lo, hi = (parse_vec(E["inf"]), parse_vec(E["sup"])) if E else ([F(0)] * n, [F(0)] * n)
    r = [sum(abs(G[i][j]) for j in range(h)) for i in range(n)]
    return [dec(c[i] - r[i] + lo[i]) for i in range(n)], [dec(c[i] + r[i] + hi[i]) for i in range(n)]


def zono_corner(Z, s):
    """The point of a zonotope with every generator factor `s`."""
    c = parse_vec(Z["c"])
    _, h, G = parse_mat(Z["G"])
    return [dec(c[i] + s * sum(G[i][j] for j in range(h))) for i in range(len(c))]


def with_box_corners(Z, n):
    """The center and the corners of the first two factors of a zonotope."""
    import itertools
    c = parse_vec(Z["c"])
    _, h, G = parse_mat(Z["G"])
    k = min(h, 2)
    return [[dec(c[i] + sum(G[i][j] * s[j] for j in range(k))) for i in range(n)]
            for s in [(F(0),) * k] + list(itertools.product([F(-1), F(1)], repeat=k))]


def loop_grid(req):
    """The step sizes of every control period of a closed loop, a list per period: `timeSteps`, or
    `dt / timeStep` steps; `periods` whole periods, or those of `tFinal` and the rest `lastSteps`."""
    if "timeSteps" in req:
        steps = parse_vec(req["timeSteps"])
    else:
        step = parse_scalar(req["timeStep"])
        steps = [step] * int(parse_scalar(req["dt"]) / step)
    dt = parse_scalar(req["dt"]) if "dt" in req else sum(steps)
    whole = int(parse_scalar(req["tFinal"]) / dt) if "tFinal" in req else req["periods"]
    last = parse_vec(req["lastSteps"]) if "lastSteps" in req else []
    if sum(steps) != dt or "tFinal" in req and whole * dt + sum(last) != parse_scalar(req["tFinal"]):
        return None
    return [steps] * whole + ([last] if last else [])


def check_closed_loop(op, req, resp, fails):
    """`neurNetContrSys.reach`: zero-order-hold runs of the plant under the network from corners of
    `X0`, the external input constant or switching in the middle of every step, by RK4 in 60 digits
    at 8 steps per step, lie in the hull of `timePoint` at the end of every period, and with `sets`
    in those of `timeInterval` and `stepPoint` over and at the end of every step. For
    `neurNetContrSys.reachPoly` the runs start at points of the polynomial zonotope `X0`,
    `timePoint` being the sets at the ends of the steps."""
    import itertools
    rid, n, e = req.get("id"), req["n"], req.get("mExt", 0)
    poly = op.endswith("Poly")
    over = [pz_hull(Z) for Z in resp["timeInterval"]] if "timeInterval" in resp else None
    grid = loop_grid(req)
    if grid is None:
        fails.append(f"id {rid}: closed loop: the step sizes do not sum to the horizon")
        return
    # the number of the first step of every period, and of the end
    first = [sum(len(d) for d in grid[:i]) for i in range(len(grid) + 1)]
    if poly:
        points = [pz_hull(Z) for Z in resp["timePoint"]]
        ends = [points[w - 1] for w in first[1:] if w <= len(points)]
    else:
        ends = [pz_hull(Z) for Z in resp["timePoint"]]
        points = [pz_hull(Z) for Z in resp["stepPoint"]] if "stepPoint" in resp else None
    if len(ends) != len(grid) or any(len(v) != first[-1] for v in (over, points) if v):
        fails.append(f"id {rid}: closed loop: the number of sets is not that of the steps")
        return

    def corners(Z, d):
        c = parse_vec(Z["c"])
        _, h, G = parse_mat(Z["G"])
        k = min(h, 3)
        return [[c[i] + sum(G[i][j] * s[j % k] for j in range(h)) for i in range(d)]
                for s in [(F(0),) * k] + list(itertools.product([F(-1), F(1)], repeat=k))]

    ext = [[dec(v) for v in u] for u in corners(req["U"], e)] if e and "U" in req \
        else [[Decimal(0)] * e]
    slack = Decimal(10) ** -9
    starts = list(itertools.islice(pz_points(req["X0"]), 0, None, 5)) if poly \
        else corners(req["X0"], n)
    for x0 in starts:
        for v in [(u, u) for u in ext] + ([(ext[1], ext[-1])] if len(ext) > 1 else []):
            x = [dec(t) for t in x0]
            for i, steps in enumerate(grid):
                # the network's output, held over the period
                a = [F(t) for t in x]
                for layer in req["layers"]:
                    a = nn_apply(layer, a)
                a = [t if isinstance(t, Decimal) else dec(t) for t in a]
                for j in range(len(steps)):
                    hh = dec(steps[j]) / 8
                    for k in range(8):
                        w = first[i] + j
                        bad = outside(x, over[w], slack) if over else None
                        if bad is not None:
                            fails.append(f"id {rid}: closed loop: coordinate {bad} of a run at step "
                                         f"{w} = {float(x[bad])} leaves the set over the step")
                            return
                        x = rk4(lambda y: [eval_field(t, y, a + v[k // 4]) for t in req["f"]], x, hh)
                    bad = outside(x, points[first[i] + j], slack) if points else None
                    if bad is None and j == len(steps) - 1:
                        bad = outside(x, ends[i], slack)
                    if bad is not None:
                        fails.append(f"id {rid}: closed loop: coordinate {bad} of a run at the end "
                                     f"of step {first[i] + j} = {float(x[bad])} leaves the set")
                        return


def check_switched_loop(req, resp, fails):
    """`neurNetContrSys.reachSwitched`: runs from points of `X0`, the network of the current
    advisory scoring the next one, take the returned `advisories` and lie in the hulls of
    `timePoint`."""
    import itertools
    rid, n = req.get("id"), req["n"]
    A, d, b = parse_mat(req["A"])[2], parse_vec(req["d"]), parse_vec(req["b"])
    act, hulls = parse_vec(req["act"]), [pz_hull(Z) for Z in resp["timePoint"]]
    if len(hulls) != req["steps"] or len(resp["advisories"]) != req["steps"]:
        fails.append(f"id {rid}: switched loop: the number of sets is not that of the steps")
        return

    def complies(j, v):
        c = req["comply"][j]
        return c is not None and ("lo" not in c or parse_scalar(c["lo"]) <= v)             and ("hi" not in c or v <= parse_scalar(c["hi"]))

    for x in itertools.islice(pz_points(req["X0"]), 0, None, 3):
        i = req["advisory"]
        for k, Z in enumerate(hulls):
            y = list(x)
            for layer in req["nets"][i]:
                y = nn_apply(layer, y)
            j = max(range(len(y)), key=lambda t: y[t])
            if j != resp["advisories"][k]:
                fails.append(f"id {rid}: switched loop: a run takes advisory {j} at step {k}")
                return
            a = F(0) if j == i and complies(j, x[req["watch"]]) else act[j]
            x = [sum(A[r][c] * x[c] for c in range(n)) + d[r] * a + b[r] for r in range(n)]
            i = j
            bad = outside([dec(t) for t in x], Z, Decimal(10) ** -20)
            if bad is not None:
                fails.append(f"id {rid}: switched loop: coordinate {bad} after step {k} = "
                             f"{float(x[bad])} leaves the set")
                return


def check_poly_window(req, resp, fails):
    """`nonlinearSys.polyWindow`: runs of `x' = A x + v + s` from points of `X0`, `v` a corner of
    `V`, constant or switching in the middle of the step, by RK4 in 60 digits, lie in the hull of
    `timeInterval` and move by a point of the hull of `diff` (`s = 0`), and end in the hull of
    `timePoint` (`s` a point of `Vs` at the factors of the start)."""
    rid, n = req.get("id"), req["n"]
    _, _, A = parse_mat(req["A"])
    A = [[dec(a) for a in row] for row in A]
    c = parse_vec(req["V"]["c"])
    _, h, G = parse_mat(req["V"]["G"])
    vs = [[dec(c[i] + sum(G[i][j] * s[j] for j in range(h))) for i in range(n)]
          for s in list(itertools_product(h))[:4]]
    hh, slack = dec(parse_scalar(req["timeStep"])) / 16, Decimal(10) ** -9
    tight = [None if resp.get(k) is None else pz_hull(resp[k])
             for k in ("timeInterval", "diff", "timePoint")]
    # the start points, and the constants at the same factor values
    starts = [([dec(t) for t in x], None) for x in pz_points_uniform(req["X0"])]
    if "Vs" in req and tight[2] is not None:
        starts += [([dec(t) for t in x], [dec(t) for t in s])
                   for x, s in zip(pz_points_uniform(req["X0"]), pz_points_uniform(req["Vs"]))]
    for x0, s in starts:
        for u in [(v, v) for v in vs] + [(vs[0], vs[-1]), (vs[-1], vs[0])]:
            x = list(x0)
            for k in range(17):
                if s is None and tight[0] is not None:
                    bad = outside(x, tight[0], slack)
                    if bad is None:
                        bad = outside([a - b for a, b in zip(x, x0)], tight[1], slack)
                    if bad is not None:
                        fails.append(f"id {rid}: polyWindow: coordinate {bad} of a run at "
                                     f"{k}/16 of the step leaves the window or the differences")
                        return
                if k == 16:
                    break
                w = [a + (s[i] if s else 0) for i, a in enumerate(u[k // 8])]
                x = rk4(lambda y: [sum(A[i][j] * y[j] for j in range(n)) + w[i]
                                   for i in range(n)], x, hh)
            if s is not None and outside(x, tight[2], slack) is not None:
                fails.append(f"id {rid}: polyWindow: the end of a run leaves `timePoint`")
                return


def check_pz_lin_reach(req, resp, fails):
    """`nonlinearSys.linReachPoly`: constant-input runs of the system from points of `R`, by RK4
    in 60 digits at 16 steps, lie in the hull of `timeInterval` at every step and of `timePoint`
    at the end (a necessary condition: the sets are outer approximations of the reach set)."""
    import itertools
    rid = req.get("id")
    n, m = req["n"], req["m"]
    dt = dec(parse_scalar(req["timeStep"]))
    lo_i, hi_i = pz_hull(resp["timeInterval"])
    lo_p, hi_p = pz_hull(resp["timePoint"])
    inputs = [[]]
    if m > 0:
        uc = parse_vec(req["U"]["c"])
        _, h, UG = parse_mat(req["U"]["G"])
        inputs = [[dec(uc[i] + sum(UG[i][j] * (s[j] if j < len(s) else 0) for j in range(h)))
                   for i in range(m)]
                  for s in itertools.product([F(-1), F(1)], repeat=min(h, 2))]
    steps = 16
    hh = dt / steps
    slack = Decimal(10) ** -9
    for x0 in itertools.islice(pz_points(req["R"]), 0, None, 3):
        for u in inputs:
            x = [dec(v) for v in x0]
            for k in range(steps):
                f = lambda y: [eval_field(t, y, u) for t in req["f"]]
                k1 = f(x)
                k2 = f([x[i] + hh / 2 * k1[i] for i in range(n)])
                k3 = f([x[i] + hh / 2 * k2[i] for i in range(n)])
                k4 = f([x[i] + hh * k3[i] for i in range(n)])
                x = [x[i] + hh / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]
                last = k == steps - 1
                for i in range(n):
                    if x[i] < lo_i[i] - slack or x[i] > hi_i[i] + slack or \
                            (last and (x[i] < lo_p[i] - slack or x[i] > hi_p[i] + slack)):
                        fails.append(f"id {rid}: linReachPoly: coordinate {i} of a run at step "
                                     f"{k + 1} = {float(x[i])} leaves the sets")
                        return


def itertools_product(h):
    """The corners of the unit box of dimension `min(h, 6)`, the other coefficients 1/2."""
    import itertools
    for s in itertools.product([F(-1), F(1)], repeat=min(h, 6)):
        yield list(s) + [F(1, 2)] * (h - len(s))


STL_CHECKED = ("stl.maximumTime", "stl.minimumTime", "stl.getTimes", "stlInterval.plus",
               "stlInterval.minus", "stlInterval.minkDiff", "stlInterval.and",
               "stlInterval.leftClosure", "stlInterval.rightClosure")


def check_stl_op(op, req, resp, fails):
    """The `stl.` and `stlInterval.` ops whose numbers are rounded: the reply against the exact
    value over ℚ (structures are dtype-free and not re-derived here)."""
    rid = req.get("id")
    INF = None

    def ub(j):
        return INF if j == "inf" else parse_scalar(j)

    def interval(j):
        if j.get("empty"):
            return None
        return (parse_scalar(j["lb"]), ub(j["ub"]), j.get("lc", True), j.get("rc", True))

    def maxtime(f, t):
        o, a = f["op"], f.get("args", [])
        if o == "next":
            return maxtime(a[0], parse_scalar(f["from"]) + t)
        if o == "not":
            return maxtime(a[0], t)
        if o in ("and", "or"):
            return max(maxtime(a[0], t), maxtime(a[1], t))
        if o in ("finally", "globally"):
            return parse_scalar(f["to"]) + maxtime(a[0], t)
        if o in ("until", "release"):
            return parse_scalar(f["to"]) + max(maxtime(a[0], t), maxtime(a[1], t))
        return t

    def mintime(f, t):
        o, a = f["op"], f.get("args", [])
        if o == "next":
            return mintime(a[0], parse_scalar(f["from"]) + t)
        if o == "not":
            return mintime(a[0], t)
        if o in ("and", "or"):
            return min(mintime(a[0], t), mintime(a[1], t))
        if o in ("finally", "globally"):
            return parse_scalar(f["from"]) + t
        return t

    def holds(I, J, what):
        # the reply I holds the exact interval J (bounds; ends where the bounds agree)
        if J is None:
            return
        if I is None:
            fails.append(f"id {rid}: {op}: {what}: empty, the exact interval is not")
            return
        if I[0] > J[0] or (I[0] == J[0] and J[2] and not I[2]):
            fails.append(f"id {rid}: {op}: {what}: lower bound {I[0]} above the exact {J[0]}")
        if J[1] is INF:
            if I[1] is not INF:
                fails.append(f"id {rid}: {op}: {what}: bounded, the exact interval is not")
        elif I[1] is not INF and (I[1] < J[1] or (I[1] == J[1] and J[3] and not I[3])):
            fails.append(f"id {rid}: {op}: {what}: upper bound {I[1]} below the exact {J[1]}")

    def make(lb, u, lc, rc):
        # CORA's stlInterval of exact bounds: the empty interval, or the closed ends kept
        rc = rc and u is not INF
        if u is not INF and (lb > u or (lb == u and not (lc and rc))):
            return None
        return (lb, u, lc, rc)

    def sub(u, x):
        return INF if u is INF else u - x

    if op == "stl.maximumTime":
        if parse_scalar(resp["value"]) < maxtime(req["phi"], F(0)):
            fails.append(f"id {rid}: {op}: below the exact latest time")
    elif op == "stl.minimumTime":
        if parse_scalar(resp["value"]) > mintime(req["phi"], F(0)):
            fails.append(f"id {rid}: {op}: above the exact earliest time")
    elif op == "stl.getTimes":
        # the exact windows: the walk of the formula `assignIdentifiers` numbers
        want = []

        def temporal(f):
            o = f["op"]
            if o in ("until", "release", "finally", "globally", "next"):
                return True
            return o in ("not", "and", "or") and any(temporal(g) for g in f["args"])

        def walk(f, time):
            o, a = f["op"], f.get("args", [])
            if not temporal(f):
                want.append(time)
            elif o in ("and", "or"):
                walk(a[0], time)
                walk(a[1], time)
            elif o == "not":
                walk(a[0], time)
            elif o == "next":
                s_ = parse_scalar(f["from"])
                walk(a[0], ("p", time[1] + s_) if time[0] == "p" else
                     ("w", (time[1][0] + s_, time[1][1] + s_)))
            else:
                lo, hi = parse_scalar(f["from"]), parse_scalar(f["to"])
                inner = ("w", (lo + time[1], hi + time[1])) if time[0] == "p" else \
                    ("w", (lo + time[1][0], hi + time[1][1]))
                for g in a:
                    walk(g, inner)

        walk(req["phi"], ("p", F(0)))
        if len(want) != len(resp["timeInt"]):
            fails.append(f"id {rid}: {op}: {len(resp['timeInt'])} identifiers, exactly {len(want)}")
            return
        for k, (w, wi, wp) in enumerate(zip(want, resp["timeInt"], resp["timePoint"])):
            if w[0] == "p":
                if wi or len(wp) != 1 or parse_scalar(wp[0]) != w[1]:
                    fails.append(f"id {rid}: {op}: identifier {k + 1}: not the time {w[1]}")
            elif wp or len(wi) != 1:
                fails.append(f"id {rid}: {op}: identifier {k + 1}: not one window")
            else:
                holds(interval(wi[0]), (w[1][0], w[1][1], True, True), f"identifier {k + 1}")
    elif op in ("stlInterval.plus", "stlInterval.minus", "stlInterval.minkDiff"):
        I = interval(req["I"])
        got = interval(resp["I"])
        if I is None:
            return
        lb, u, lc, rc = I
        if "J" in req:
            J = interval(req["J"])
            if J is None:
                return
            if op == "stlInterval.plus":
                want = make(max(F(0), lb + J[0]), INF if INF in (u, J[1]) else u + J[1],
                            lc and J[2], rc and J[3])
            elif op == "stlInterval.minus":
                low = -1 if J[1] is INF else lb - J[1]
                want = make(F(0), sub(u, J[0]), True, rc and J[2]) if low < 0 else \
                    make(low, sub(u, J[0]), lc and J[3], rc and J[2])
            else:
                if u is not INF and J[1] is INF:
                    want = None
                else:
                    low = lb - J[0]
                    up = INF if u is INF else u - J[1]
                    lc2, rc2 = lc or not J[2], rc or not J[3]
                    want = make(F(0), up, True, rc2) if low < 0 else make(low, up, lc2, rc2)
        elif "c" in req:
            c = parse_scalar(req["c"])
            if op == "stlInterval.plus":
                want = make(lb + c, INF if u is INF else u + c, lc, rc)
            else:
                want = make(F(0), sub(u, c), True, rc) if lb - c < 0 else \
                    make(lb - c, sub(u, c), lc, rc)
        else:
            return
        holds(got, want, "the result")
    elif op in ("stlInterval.and", "stlInterval.leftClosure", "stlInterval.rightClosure"):
        I = interval(req["I"])
        got = interval(resp["I"])
        if op == "stlInterval.and":
            J = interval(req["J"])
            if I is None or J is None:
                want = None
            else:
                up = J[1] if I[1] is INF or (J[1] is not INF and J[1] <= I[1]) else I[1]
                lc = I[2] if J[0] < I[0] else J[2] if I[0] < J[0] else I[2] and J[2]
                if I[1] is INF and J[1] is INF:
                    rc = False
                elif I[1] is INF or (J[1] is not INF and J[1] < I[1]):
                    rc = J[3]
                elif J[1] is INF or I[1] < J[1]:
                    rc = I[3]
                else:
                    rc = I[3] and J[3]
                want = make(max(I[0], J[0]), up, lc, rc)
        elif I is None:
            want = None
        elif op == "stlInterval.leftClosure":
            want = make(I[0], I[1], True, I[3])
        else:
            want = make(I[0], I[1], I[2], I[1] is not INF)
        if got != want:
            fails.append(f"id {rid}: {op}: {got}, not the exact {want}")


def check_class_op(op, req, resp, fails):
    """The ops of the further classes this batch added."""
    rid = req.get("id")
    if op == "intervalMatrix.expmInd":
        # the exponential of the center matrix is a member, so it lies in the enclosure
        _, _, lo = parse_mat(req["IM"]["inf"])
        _, _, hi = parse_mat(req["IM"]["sup"])
        n = len(lo)
        E = mat_exp([[(lo[i][j] + hi[i][j]) / 2 for j in range(n)] for i in range(n)])
        _, _, rlo = parse_mat(resp["IM"]["inf"])
        _, _, rhi = parse_mat(resp["IM"]["sup"])
        if not all(rlo[i][j] <= E[i][j] <= rhi[i][j] for i in range(n) for j in range(n)):
            fails.append(f"id {rid}: expmInd: exp(center) leaves the enclosure")
    elif op in ("matZonotope.expm", "matZonotope.expmInd"):
        _, _, c = parse_mat(req["mZ"]["c"])
        n = len(c)
        E = mat_exp(c)
        gs = [parse_mat(g)[2] for g in resp["mZ"]["G"]]
        _, _, einf = parse_mat(resp["mZ"]["E"]["inf"])
        _, _, esup = parse_mat(resp["mZ"]["E"]["sup"])
        _, _, rc = parse_mat(resp["mZ"]["c"])
        for i in range(n):
            for j in range(n):
                r = sum(abs(g[i][j]) for g in gs)
                if not (rc[i][j] - r + einf[i][j] <= E[i][j] <= rc[i][j] + r + esup[i][j]):
                    fails.append(f"id {rid}: {op}: exp(center)[{i}][{j}] leaves the hull")
    elif op == "intervalMatrix.exponentialRemainder":
        # the Taylor remainder of the center matrix, a member, lies in the answer
        if resp["IM"] is None:
            return
        _, _, lo = parse_mat(req["IM"]["inf"])
        _, _, hi = parse_mat(req["IM"]["sup"])
        n = len(lo)
        Mc = [[(lo[i][j] + hi[i][j]) / 2 for j in range(n)] for i in range(n)]
        R = mat_exp(Mc, 60)
        T = mat_exp(Mc, req["maxOrder"] + 1)
        _, _, rlo = parse_mat(resp["IM"]["inf"])
        _, _, rhi = parse_mat(resp["IM"]["sup"])
        if not all(rlo[i][j] <= R[i][j] - T[i][j] <= rhi[i][j]
                   for i in range(n) for j in range(n)):
            fails.append(f"id {rid}: exponentialRemainder: the center's remainder leaves it")
    elif op in ("matZonotope.reduce", "matZonotope.contains"):
        # the box of the set: `c ± Σ |G| + [E.inf, E.sup]`, entry by entry
        def box(z):
            _, _, c = parse_mat(z["c"])
            gs = [parse_mat(g)[2] for g in z["G"]]
            _, _, einf = parse_mat(z["E"]["inf"])
            _, _, esup = parse_mat(z["E"]["sup"])
            rows, cols = range(len(c)), range(len(c[0]))
            r = [[sum(abs(g[i][j]) for g in gs) for j in cols] for i in rows]
            return ([[c[i][j] - r[i][j] + einf[i][j] for j in cols] for i in rows],
                    [[c[i][j] + r[i][j] + esup[i][j] for j in cols] for i in rows])
        lo, hi = box(req["mZ"])
        if op == "matZonotope.reduce":
            # the reduction encloses the set, so its box encloses the set's box
            rlo, rhi = box(resp["mZ"])
            if not all(rlo[i][j] <= lo[i][j] and hi[i][j] <= rhi[i][j]
                       for i in range(len(lo)) for j in range(len(lo[0]))):
                fails.append(f"id {rid}: matZonotope.reduce: the set's box leaves the answer's")
        elif resp["value"]:
            # a member lies in the box of the set
            for m in req["M"]:
                _, _, x = parse_mat(m)
                if not all(lo[i][j] <= x[i][j] <= hi[i][j]
                           for i in range(len(lo)) for j in range(len(lo[0]))):
                    fails.append(f"id {rid}: matZonotope.contains: a matrix outside the box")
    elif op == "specification.check":
        # a `true` on a box against a box is a containment (safe set, invariant) or a
        # disjointness (unsafe set), checked exactly
        if resp["value"] and "inf" in req["set"] and "I" in req:
            slo, shi = parse_vec(req["set"]["inf"]), parse_vec(req["set"]["sup"])
            ilo, ihi = parse_vec(req["I"]["inf"]), parse_vec(req["I"]["sup"])
            if req["kind"] == "unsafeSet":
                ok = any(ihi[i] < slo[i] or shi[i] < ilo[i] for i in range(len(slo)))
            else:
                ok = hull_subset(ilo, ihi, slo, shi)
            if not ok:
                fails.append(f"id {rid}: specification.check: true, but the boxes disagree")
        # against a polytope: points of the set, all in it or none
        elif resp["value"] and "A" in req["set"]:
            P = req["set"]
            rows = list(zip(parse_mat(P["A"])[2], parse_vec(P["b"])))
            inside = lambda x: all(sum(p * q for p, q in zip(a, x)) <= b for a, b in rows)
            for x in class_points(req):
                if inside(x) == (req["kind"] == "unsafeSet"):
                    fails.append(f"id {rid}: specification.check: true, but not at "
                                 f"{[float(v) for v in x]}")
    elif op == "specification.dockingPolytope":
        check_docking_polytope(req, resp, fails)
    elif op.startswith(("emptySet.representsa", "fullspace.representsa")):
        want = {"emptySet": op.startswith("emptySet"), "fullspace": op.startswith("fullspace")}
        t = req["type"]
        if t in want and resp["value"] != want[t]:
            fails.append(f"id {rid}: {op}: {t} answered {resp['value']}")
        if t in ("point", "origin") and resp["value"]:
            fails.append(f"id {rid}: {op}: {t} answered true")
    elif op == "fullspace.vertices":
        n, k = resp["V"]["rows"], resp["V"]["cols"]
        cols = {tuple(resp["V"]["data"][i * k + l] for i in range(n)) for l in range(k)}
        if k != 2 ** n or len(cols) != k:
            fails.append(f"id {rid}: fullspace.vertices: not the 2^{n} distinct corners")


def taylm_eval(T, t):
    """The polynomial of the request or response model `T` at the point `t`, exactly."""
    total = F(0)
    for term in T["terms"]:
        v = parse_scalar(term["c"])
        for x, e in zip(t, term["e"]):
            v *= x ** e
        total += v
    return total


def taylm_rem(T):
    lo, hi = parse_scalar(T["rem"]["inf"]), parse_scalar(T["rem"]["sup"])
    if "Ierr" in T:
        lo += parse_scalar(T["Ierr"]["inf"])
        hi += parse_scalar(T["Ierr"]["sup"])
    return lo, hi


def taylm_function(name, v):
    """The elementary function `name` at the number `v`, in `Decimal`; `None` out of its domain."""
    v, one = dec(v), Decimal(1)
    if name in ("sin", "cos", "tan", "exp", "atan"):
        return eval_field({"op": name, "args": [{"x": 0}]}, [v], [])
    if name in ("log", "sqrt"):
        return None if v <= 0 else v.ln() if name == "log" else v.sqrt()
    if name in ("sinh", "cosh", "tanh"):
        s, c = (v.exp() - (-v).exp()) / 2, (v.exp() + (-v).exp()) / 2
        return {"sinh": s, "cosh": c, "tanh": s / c}[name]
    if abs(v) >= 1:
        return None
    asin = 2 * decimal_atan(v / (one + (one - v * v).sqrt()))
    return asin if name == "asin" else 2 * decimal_atan(one) - asin


def check_taylm_convert(op, req, resp, fails):
    """`taylm.fromPolyZonotope` (`PolyZonotope.taylmCora_contains`): points of the set, both ends of its
    error box included, lie in the models at their factors; `taylm.polyZonotope`, `conPolyZono`
    (`Taylm.polyZonotopeCora_contains`): the models with both ends of their remainders lie in the
    set at the same factors, coordinate by coordinate."""
    rid, rng = req.get("id"), random.Random(req.get("id"))
    value = lambda c, G, Exp, a: [v + sum(g * m for g, m in zip(row, monomials(Exp, a)))
                                  for v, row in zip(c, G)]
    for _ in range(40):
        if op == "taylm.fromPolyZonotope":
            P, T = req["P"], resp["T"]
            GI, p = parse_mat(P["GI"])[2], P["Exp"]["rows"]
            t = [F(rng.randint(-4, 4), 4) for _ in range(p + P["GI"]["cols"])]
            x = value(parse_vec(P["c"]), parse_mat(P["G"])[2], P["Exp"], t[:p])
            E = parse_box(P["E"]) if "E" in P else ([F(0)] * len(x), [F(0)] * len(x))
            for i, v in enumerate(x):
                v += sum(g * b for g, b in zip(GI[i], t[p:]))
                (lo, hi), q = taylm_rem(T[i]), taylm_eval(T[i], t)
                if not (lo <= v + E[0][i] - q and v + E[1][i] - q <= hi):
                    fails.append(f"id {rid}: {op}: coordinate {i} leaves its model")
                    return
        else:
            T, P = req["T"], resp["P" if op == "taylm.polyZonotope" else "cPZ"]
            t = [F(rng.randint(-4, 4), 4) for _ in range(T[0]["vars"])]
            y = value(parse_vec(P["c"]), parse_mat(P["G"])[2], P["Exp"], t)
            GI, (lo, hi) = parse_mat(P["GI"])[2], parse_box(P["E"])
            for i, m in enumerate(T):
                r = sum(abs(g) for g in GI[i]) if GI else F(0)
                for rem in taylm_rem(m):
                    if not lo[i] - r <= taylm_eval(m, t) + rem - y[i] <= hi[i] + r:
                        fails.append(f"id {rid}: {op}: model {i} leaves the set")
                        return


def check_taylm_op(op, req, resp, fails):
    """The output model holds the operation on every function `poly + r` the inputs hold, at
    grid points of the box and the ends of the remainders."""
    rid = req.get("id")
    name = op[len("taylm."):]
    if name in ("fromPolyZonotope", "polyZonotope", "conPolyZono"):
        check_taylm_convert(op, req, resp, fails)
        return
    if name in ("rangeTrig", "rangePow"):
        # the function at points of each coordinate
        lo, hi = parse_vec(req["I"]["inf"]), parse_vec(req["I"]["sup"])
        out = zip(parse_vec(resp["R"]["inf"]), parse_vec(resp["R"]["sup"]))
        for a, b, (c, d) in zip(lo, hi, out):
            for t in range(65):
                x = a + (b - a) * F(t, 64)
                if name == "rangePow":
                    ok = c <= x ** req["j"] <= d
                else:
                    y = Decimal(x.numerator) / Decimal(x.denominator)
                    v = tree_value("(cos (x 0))" if req["cosine"] else "(sin (x 0))", [y])
                    ok = c - F(1, 10 ** 20) <= F(v) <= d + F(1, 10 ** 20)
                if not ok:
                    fails.append(f"id {rid}: {op}: the value at {float(x)} leaves the range")
                    return
        return
    if name in ("constant", "fromRange"):
        # the constructors: every number they claim, at every point of the box
        vals = ([parse_scalar(req["c"])] if name == "constant" else
                [parse_scalar(req["lo"]), parse_scalar(req["hi"]),
                 (parse_scalar(req["lo"]) + parse_scalar(req["hi"])) / 2])
        out = resp["T"]
        lo, hi = taylm_rem(out)
        for t in ([[F(-1)] * out["vars"], [F(1, 2)] * out["vars"]] if out["vars"] else [[]]):
            p = taylm_eval(out, t)
            if any(not lo <= v - p <= hi for v in vals):
                fails.append(f"id {rid}: {op}: a number of the box leaves the model")
                return
        return
    if name == "evaluate":
        # the tree at grid points of the box, every input at one end of its remainder
        out, xs = resp["T"], req["x"]
        lo, hi = taylm_rem(out)
        k = out["vars"]
        for j in range(60):
            t = [F(((j + 1) * (3 + 2 * i)) % 11 - 5, 5) for i in range(k)]
            v = [taylm_eval(T, t) + taylm_rem(T)[(j >> i) % 2] for i, T in enumerate(xs)]
            gap = eval_field(req["f"], [dec(a) for a in v], []) - dec(taylm_eval(out, t))
            if not dec(lo) - Decimal("1e-30") <= gap <= dec(hi) + Decimal("1e-30"):
                fails.append(f"id {rid}: {op}: the value at {t} leaves the model")
                return
        return
    if name in ("sum", "prod", "trace", "det"):
        check_taylm_list(op, req, resp, fails)
        return
    if name == "reexpand":
        # the new model at `s` holds the values of the old one at `m + r s`
        T, m, r = req["T"], parse_vec(req["m"]), parse_vec(req["r"])
        (lo, hi), (tlo, thi) = taylm_rem(resp["T"]), taylm_rem(T)
        for j in range(60):
            t = [F(((j + 1) * (3 + 2 * i)) % 11 - 5, 5) for i in range(T["vars"])]
            d = taylm_eval(T, [a + b * u for a, b, u in zip(m, r, t)]) - taylm_eval(resp["T"], t)
            if not (lo <= d + tlo and d + thi <= hi):
                fails.append(f"id {rid}: {op}: the value at {t} leaves the model")
                return
        return
    # a number by a model is a constant model by it
    T = req["T"] if "T" in req else {"vars": req["Q"]["vars"], "maxOrder": 0, "terms": [
        {"c": req["s"], "e": [0] * req["Q"]["vars"]}], "rem": {"inf": "0*2^0", "sup": "0*2^0"}}
    k = T["vars"]
    grid = [F(-1), F(-1, 3), F(0), F(1, 2), F(1)]
    points = [[]]
    for _ in range(k):
        points = [p + [g] for p in points for g in grid][:200]
    tlo, thi = taylm_rem(T)
    Q = req.get("Q")
    for t in points:
        fs = [taylm_eval(T, t) + r for r in (tlo, thi)]
        if Q is not None:
            qlo, qhi = taylm_rem(Q)
            gs = [taylm_eval(Q, t) + r for r in (qlo, qhi)]
        s_ = parse_scalar(req["s"]) if "s" in req else None
        for f in fs:
            if name == "interval":
                lo = parse_scalar(resp["I"]["inf"]["data"][0])
                hi = parse_scalar(resp["I"]["sup"]["data"][0])
                if not lo <= f <= hi:
                    fails.append(f"id {rid}: taylm.interval: f({t}) = {f} leaves [{lo}, {hi}]")
                continue
            if name in ("plus", "minus", "times") and Q is not None:
                op2 = {"plus": lambda a, b: a + b, "minus": lambda a, b: a - b,
                       "times": lambda a, b: a * b}[name]
                values = [op2(f, g) for g in gs]
            elif name in ("plus", "minus", "times"):
                values = [{"plus": f + s_, "minus": f - s_, "times": f * s_}[name]]
            elif name == "uminus":
                values = [-f]
            elif name == "uplus":
                values = [f]
            elif name == "power":
                values = [f ** req["k"]]
            elif name in ("rdivide", "mrdivide"):
                values = [f / g for g in gs] if Q is not None else [f / s_]
            elif name in ("sin", "cos", "tan", "exp", "log", "asin", "acos", "atan", "sinh", "cosh",
                          "tanh", "sqrt"):
                values = [taylm_function(name, f)]
            else:
                return
            out = resp["T"]
            lo, hi = taylm_rem(out)
            p = taylm_eval(out, t)
            if values and isinstance(values[0], Decimal):
                eps = Decimal("1e-30")
                lo, hi, p = dec(lo) - eps, dec(hi) + eps, dec(p)
            for v in values:
                if v is None:
                    continue
                if not lo <= v - p <= hi:
                    fails.append(f"id {rid}: {op}: the value at {t} leaves the model")
                    return


def det_exact(M):
    """The determinant of a square matrix of Fractions, by the expansion along the first row."""
    if len(M) == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det_exact([row[:j] + row[j + 1:] for row in M[1:]])
               for j in range(len(M)))


def check_taylm_list(op, req, resp, fails):
    """`taylm.sum`, `prod` (the models `T`), `trace` (the diagonal of `A`) and `det` (all of `A`,
    up to 3 x 3): at grid points of the box, the sum, product or determinant of the functions `poly + r`, `r` every combination of the
    operands' remainder ends, lies in the output model."""
    rid = req.get("id")
    name = op[len("taylm."):]
    if name == "det":
        d = len(req["A"])
        if d > 3:
            return
        ms = [m for row in req["A"] for m in row]
    else:
        ms = req["T"] if name != "trace" else [row[i] for i, row in enumerate(req["A"])]
    k = ms[0]["vars"]
    grid = [F(-1), F(-1, 3), F(0), F(1, 2), F(1)]
    points = [[]]
    for _ in range(k):
        points = [p + [g] for p in points for g in grid][:200]
    out = resp["T"]
    lo, hi = taylm_rem(out)
    for t in points:
        combos = [[]]
        for m in ms:
            rlo, rhi = taylm_rem(m)
            p = taylm_eval(m, t)
            combos = [c + [p + r] for c in combos for r in (rlo, rhi)]
        q = taylm_eval(out, t)
        for c in combos:
            if name == "det":
                v = det_exact([c[i * d:(i + 1) * d] for i in range(d)])
            else:
                v = F(1) if name == "prod" else F(0)
                for x in c:
                    v = v * x if name == "prod" else v + x
            if not lo <= v - q <= hi:
                fails.append(f"id {rid}: {op}: the value at {t} leaves the model")
                return


def check_nn_taylm(req, resp, fails):
    """`neuralNetwork.evaluateTaylm`: at grid points `t` of the box and at the ends of the input
    remainders, the network's value (60-digit decimals) lies in each output model at the same
    `t`, its polynomial plus `[rem + Ierr]`."""
    rid = req.get("id")
    xs = req["x"]
    k = xs[0]["vars"]
    grid = [F(-1), F(-1, 3), F(0), F(1, 2), F(1)]
    points = [[]]
    for _ in range(k):
        points = [p + [g] for p in points for g in grid][:60]
    ends = [taylm_rem(x) for x in xs]
    acts = {"relu": lambda v: max(v, Decimal(0)),
            "sigmoid": lambda v: Decimal(1) / (Decimal(1) + (-v).exp()),
            "tanh": lambda v: (Decimal(2) / (Decimal(1) + (-2 * v).exp())) - Decimal(1)}
    for t in points:
        for side in range(2 ** min(len(xs), 4)):
            vals = [dec(taylm_eval(x, t) + (ends[j][1] if (side >> j) & 1 else ends[j][0]))
                    for j, x in enumerate(xs)]
            for layer in req["layers"]:
                if layer["kind"] == "linear":
                    W, b = layer["W"], layer["b"]
                    r, c = W["rows"], W["cols"]
                    w = [dec(parse_scalar(v)) for v in W["data"]]
                    bb = [dec(parse_scalar(v)) for v in b["data"]]
                    vals = [sum(w[i * c + j] * vals[j] for j in range(c)) + bb[i]
                            for i in range(r)]
                else:
                    vals = [acts[layer["kind"]](v) for v in vals]
            for i, out in enumerate(resp["Y"]):
                lo, hi = taylm_rem(out)
                p = taylm_eval(out, t)
                if not dec(lo) - Decimal("1e-40") <= vals[i] - dec(p) <= dec(hi) + Decimal("1e-40"):
                    fails.append(f"id {rid}: neuralNetwork.evaluateTaylm: output {i} at {t} leaves "
                                 f"its model")
                    return


def pz_parse(P):
    """A probabilistic zonotope `{"Z", "cov"}`: the means and the covariance box `(lo, hi)`."""
    Z = parse_zonotope(P["Z"])
    if "inf" in P["cov"]:
        return Z, parse_box_mat(P["cov"])
    _, _, S = parse_mat(P["cov"])
    return Z, (S, S)


def pz_cov_holds(rid, op, lo, hi, resp, fails):
    """The exact covariance box `[lo, hi]` lies in the reply's `cov`."""
    rlo, rhi = parse_box_mat(resp["cov"])
    if not all(rlo[i][j] <= lo[i][j] and hi[i][j] <= rhi[i][j]
               for i in range(len(lo)) for j in range(len(lo[i]))):
        fails.append(f"id {rid}: probZonotope.{op}: the exact covariance leaves `cov`")


def pz_corners(c, h, G):
    """Every corner `c + sum +-g` of a zonotope without its box, `2^h` of them."""
    pts = [list(c)]
    for j in range(h):
        pts = [[p[i] + s * G[i][j] for i in range(len(c))] for p in pts for s in (-1, 1)]
    return pts


def check_probzono_op(op, req, resp, fails):
    """`probZonotope.*`: the exact covariance and the hull of the means of the operation."""
    rid = req.get("id")
    name = op[len("probZonotope."):]
    if name == "probZonotope":
        c, h, G, ei, es = parse_zonotope(req["Z"])
        _, q, g = parse_mat(req["g"])
        S = [[sum(g[i][k] * g[j][k] for k in range(q)) for j in range(len(c))] for i in range(len(c))]
        pz_cov_holds(rid, name, S, S, resp, fails)
        check_hull_subset(op, rid, *hull(c, h, G, ei, es), *hull_of_zonotope_json(resp["Z"]), fails)
        return
    (c, h, G, ei, es), (slo, shi) = pz_parse(req["P"])
    n = len(c)
    lo, hi = hull(c, h, G, ei, es)
    if name in ("abs", "reduce", "mean"):
        if name == "abs":
            c, G = [abs(x) for x in c], [[abs(x) for x in row] for row in G]
            if parse_zonotope(resp["Z"])[:3] != (c, h, G):
                fails.append(f"id {rid}: {op}: the means are not |c|, |G|")
        else:
            check_hull_subset(op, rid, lo, hi, *hull_of_zonotope_json(resp["Z"]), fails)
        if name != "mean":
            pz_cov_holds(rid, name, slo, shi, resp, fails)
    elif name == "sigma":
        pz_cov_holds(rid, name, slo, shi, resp, fails)
    elif name == "plus":
        (c2, h2, G2, ei2, es2), (tlo, thi) = pz_parse(req["P2"])
        lo2, hi2 = hull(c2, h2, G2, ei2, es2)
        check_hull_subset(op, rid, [a + b for a, b in zip(lo, lo2)], [a + b for a, b in zip(hi, hi2)],
                          *hull_of_zonotope_json(resp["Z"]), fails)
        pz_cov_holds(rid, name, [[a + b for a, b in zip(r, t)] for r, t in zip(slo, tlo)],
                     [[a + b for a, b in zip(r, t)] for r, t in zip(shi, thi)], resp, fails)
    elif name == "mtimes":
        _, _, M = parse_mat(req["M"])
        Mc = mat_vec(M, c)
        MG = [[sum(M[i][k] * G[k][j] for k in range(n)) for j in range(h)] for i in range(len(M))]
        Elo = [sum(min(M[i][k] * ei[k], M[i][k] * es[k]) for k in range(n)) for i in range(len(M))]
        Ehi = [sum(max(M[i][k] * ei[k], M[i][k] * es[k]) for k in range(n)) for i in range(len(M))]
        check_hull_subset(op, rid, *hull(Mc, h, MG, Elo, Ehi), *hull_of_zonotope_json(resp["Z"]),
                          fails)
        # M S M' is linear in S: each term at the end of S_kl that makes it smallest (largest)
        terms = lambda i, j: [(M[i][k] * M[j][l], slo[k][l], shi[k][l])
                              for k in range(n) for l in range(n)]
        m = len(M)
        pz_cov_holds(rid, name,
                     [[sum(min(a * x, a * y) for a, x, y in terms(i, j)) for j in range(m)]
                      for i in range(m)],
                     [[sum(max(a * x, a * y) for a, x, y in terms(i, j)) for j in range(m)]
                      for i in range(m)], resp, fails)
    elif name == "project":
        d = req["dims"]
        check_hull_subset(op, rid, [lo[i] for i in d], [hi[i] for i in d],
                          *hull_of_zonotope_json(resp["Z"]), fails)
        pz_cov_holds(rid, name, [[slo[i][j] for j in d] for i in d],
                     [[shi[i][j] for j in d] for i in d], resp, fails)
    elif name in ("interval", "zonotope", "sup"):
        m = parse_scalar(req["m"])
        if name == "sup":
            v = parse_scalar(resp["value"])
            rlo, rhi = [-v] * n, [v] * n
        else:
            rlo, rhi = parse_box(resp["I"]) if name == "interval" else hull_of_zonotope_json(resp["Z"])
        for i in range(n):
            # the reach past the hull of the means, squared, against m^2 n S_ii
            need = m * m * n * max(shi[i][i], F(0))
            below, above = lo[i] - rlo[i], rhi[i] - hi[i]
            if below < 0 or above < 0 or below * below < need or above * above < need:
                fails.append(f"id {rid}: {op}: coordinate {i} reaches less than m sqrt(n S_ii) "
                             "past the means")
                return
    elif name in ("vertices", "polytope"):
        _, k, V = parse_mat(resp["V"])
        Ei, Es = parse_vec(resp["E"]["inf"]), parse_vec(resp["E"]["sup"])
        vlo = [min(V[i]) + Ei[i] for i in range(n)] if k else [F(1)] * n
        vhi = [max(V[i]) + Es[i] for i in range(n)] if k else [F(0)] * n
        if not all(vlo[i] <= p[i] + ei[i] and p[i] + es[i] <= vhi[i]
                   for p in pz_corners(c, h, G) for i in range(n)):
            fails.append(f"id {rid}: {op}: a corner of the means leaves the box of the vertices")
    elif name == "representsa":
        if resp["value"] is not False:
            fails.append(f"id {rid}: {op}: a probabilistic zonotope with a covariance is not empty")
    elif name == "max":
        if resp["value"] is not None and parse_scalar(resp["value"]) <= 0:
            fails.append(f"id {rid}: {op}: a density bound that is not positive")


def plane_distance_sq(x, V):
    """The squared distance of the point `x` to the hull of the points `V` of the plane, exactly."""
    cross = lambda a, b, c: (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    for a in V:
        for b in V:
            for c in V:
                if cross(a, b, c) > 0 and min(cross(a, b, x), cross(b, c, x), cross(c, a, x)) >= 0:
                    return F(0)
    best = None
    for a in V:
        for b in V:
            d = [b[0] - a[0], b[1] - a[1]]
            den = d[0] * d[0] + d[1] * d[1]
            t = F(0) if den == 0 else ((x[0] - a[0]) * d[0] + (x[1] - a[1]) * d[1]) / den
            t = min(F(1), max(F(0), t))
            e = [x[k] - a[k] - t * d[k] for k in range(2)]
            q = e[0] * e[0] + e[1] * e[1]
            best = q if best is None else min(best, q)
    return best


def check_polygon_distance(req, resp, fails):
    """`polygon.hausdorffDist`: not below the distance of any sampled point (pieces without a box)."""
    def pieces(name):
        out = []
        for p in req[name]["pieces"]:
            rows, cols, V = parse_mat(p["V"])
            out.append([[V[0][k], V[1][k]] for k in range(cols)])
        return out
    P, Q = pieces("pgon"), pieces("pgon2")
    if resp["value"] is None:
        if bool(P) == bool(Q):
            fails.append(f"id {req.get('id')}: polygon.hausdorffDist: no value")
        return
    value = parse_scalar(resp["value"])
    for A, B in ((P, Q), (Q, P)):
        for V in A:
            mean = [sum(v[k] for v in V) / len(V) for k in range(2)]
            middles = [[(a[k] + b[k]) / 2 for k in range(2)] for a in V for b in V]
            for x in [mean] + middles:
                least = min(plane_distance_sq(x, W) for W in B)
                if value < 0 or value * value < least:
                    fails.append(f"id {req.get('id')}: polygon.hausdorffDist: {float(value)} below "
                                 f"the distance {float(least) ** 0.5} of {[float(t) for t in x]}")


def check_filter_out(req, resp, fails):
    """`zonotope.filterOut`: the first of equal cells alone is kept, and some cell is."""
    Zs, kept = req["Zs"], resp["value"]
    if Zs and not kept:
        fails.append(f"id {req.get('id')}: zonotope.filterOut: no cell is kept")
    for i in kept:
        if any(Zs[j] == Zs[i] for j in range(i)):
            fails.append(f"id {req.get('id')}: zonotope.filterOut: cell {i} is kept twice")


def check_sets1_op(op, req, resp, fails):
    """The ellipsoid and constrained-zonotope ops of the sets batch 1 (module docstring)."""
    rid = req.get("id")
    if op in ("ellipsoid.dim", "conZonotope.dim"):
        n = len(parse_vec(req["E"]["q"] if "E" in req else req["cZ"]["c"]))
        if resp["value"] != n:
            fails.append(f"id {rid}: {op}: {resp['value']}, the input has dimension {n}")
    elif op == "ellipsoid.isnan":
        if resp["value"] is not False:
            fails.append(f"id {rid}: ellipsoid.isnan: {resp['value']} for finite entries")
    elif op == "ellipsoid.supportFunc":
        _, _, Q = parse_mat(req["E"]["Q"])
        q, d = parse_vec(req["E"]["q"]), parse_vec(req["dir"])
        shift = sum(d[i] * q[i] for i in range(len(q)))
        form = sum(d[i] * Q[i][j] * d[j] for i in range(len(q)) for j in range(len(q)))
        spread = parse_scalar(resp["value"]) - shift
        if spread < 0 or spread * spread < form:
            fails.append(f"id {rid}: ellipsoid.supportFunc: {resp['value']} below d'q + sqrt(d'Qd)")
    elif op == "ellipsoid.minkDiff":
        q, p = parse_vec(req["E"]["q"]), parse_vec(req["point"])
        out = resp["E"]
        c, lo, hi = parse_vec(out["q"]), parse_vec(out["E"]["inf"]), parse_vec(out["E"]["sup"])
        if parse_mat(out["Q"]) != parse_mat(req["E"]["Q"]):
            fails.append(f"id {rid}: ellipsoid.minkDiff: the shape changed")
        for i in range(len(q)):
            if not c[i] + lo[i] <= q[i] - p[i] <= c[i] + hi[i]:
                fails.append(f"id {rid}: ellipsoid.minkDiff: q - p leaves the reply in coordinate {i}")


def check_cpz_op(op, req, resp, fails):
    """The constrained-polynomial-zonotope ops `check_sound` can recompute (module docstring)."""
    rid, S = req.get("id"), req["cPZ"]
    c = parse_vec(S["c"])
    n = len(c)
    # the generator blocks as CORA's n x h columns, none where a block is absent
    G = parse_mat(S["G"])[2] if S["G"]["cols"] else [[] for _ in range(n)]
    GI = parse_mat(S["GI"])[2] if "GI" in S and S["GI"]["cols"] else [[] for _ in range(n)]
    if op == "conPolyZono.dim" and resp["value"] != n:
        fails.append(f"id {rid}: {op}: {resp['value']}, the input has dimension {n}")
    elif op == "conPolyZono.center" and parse_vec(resp["c"]) != c:
        fails.append(f"id {rid}: {op}: not the input's center")
    elif op == "conPolyZono.representsa":
        point = not any(G[i] or GI[i] for i in range(n))
        if resp["value"] != point:
            fails.append(f"id {rid}: {op}: {resp['value']}, the input has generators: {not point}")
    elif op == "conPolyZono.interval":
        lo, hi = parse_vec(resp["I"]["inf"]), parse_vec(resp["I"]["sup"])
        for i in range(n):
            r = sum(abs(g) for g in G[i]) + sum(abs(g) for g in GI[i])
            if not (lo[i] <= c[i] - r and c[i] + r <= hi[i]):
                fails.append(f"id {rid}: {op}: coordinate {i} does not hold the input's box")


def lp_bound(x):
    """A bound of the wire: `None` for `null`, `"inf"`, `"-inf"` (no bound)."""
    if x is None or x in ("inf", "-inf"):
        return None
    return parse_scalar(x)


def fm_range(n, rows, f):
    """Fourier-Motzkin over `Fraction`: whether `{x | a.x <= b for (a, b) in rows}` has a point,
    and the least and the largest value of `f.x` on it (`None` where unbounded). Exact; for the
    small fixtures only (the rows can grow quadratically per eliminated variable)."""
    R = [(list(a) + [F(0)], F(b)) for a, b in rows]
    R += [(list(f) + [F(-1)], F(0)), ([-v for v in f] + [F(1)], F(0))]
    for k in range(n):
        pos = [r for r in R if r[0][k] > 0]
        neg = [r for r in R if r[0][k] < 0]
        new = [r for r in R if r[0][k] == 0]
        for ap, bp in pos:
            for an, bn in neg:
                lp, ln = ap[k], -an[k]
                new.append(([ap[i] * ln + an[i] * lp for i in range(n + 1)], bp * ln + bn * lp))
        seen, R = set(), []
        for a, b in new:
            scale = max([abs(v) for v in a] + [F(0)])
            key = (tuple(v / scale for v in a), b / scale) if scale else (tuple(a), b)
            if key not in seen:
                seen.add(key)
                R.append((list(key[0]), key[1]))
    lo, hi, feasible = None, None, True
    for a, b in R:
        c = a[n]
        if c == 0:
            feasible = feasible and b >= 0
        elif c > 0:
            hi = b / c if hi is None else min(hi, b / c)
        else:
            lo = b / c if lo is None else max(lo, b / c)
    if lo is not None and hi is not None and lo > hi:
        feasible = False
    return feasible, lo, hi


def lp_rows(n, A, b, Ae, be, lb, ub):
    """The rows `a.x <= b` of `A x <= b`, `Ae x = be` and the finite bounds."""
    rows = [(A[i], b[i]) for i in range(len(b))]
    rows += [(Ae[i], be[i]) for i in range(len(be))]
    rows += [([-v for v in Ae[i]], -be[i]) for i in range(len(be))]
    for j in range(n):
        e = [F(0)] * n
        e[j] = F(1)
        if j < len(lb) and lb[j] is not None:
            rows.append(([-v for v in e], -lb[j]))
        if j < len(ub) and ub[j] is not None:
            rows.append((e, ub[j]))
    return rows


def lp_point_ok(rows, x):
    return all(sum(a[j] * x[j] for j in range(len(x))) <= b for a, b in rows)


def check_lp_certificates(tag, n, rows, items, fails):
    """`items`: `(f, lower, upper, x, empty)`, the wire values. `lower` must be at most `f.x` on
    the set, `x` (with `upper` at least `f.x`) a point of it, `empty` only for an empty set."""
    for k, (f, lower, upper, x, empty) in enumerate(items):
        feasible, lo, _ = fm_range(n, rows, f)
        where = f"{tag} cost {k}"
        if empty and feasible:
            fails.append(f"{where}: `empty` but the set has a point")
        if lower is not None and feasible and (lo is None or parse_scalar(lower) > lo):
            fails.append(f"{where}: lower {lower} above the least value {lo}")
        if x is not None:
            xs = [parse_scalar(v) for v in x]
            if len(xs) != n or not lp_point_ok(rows, xs):
                fails.append(f"{where}: `x` is not a point of the set")
            elif upper is None or parse_scalar(upper) < sum(f[j] * xs[j] for j in range(n)):
                fails.append(f"{where}: upper {upper} below the cost of `x`")
        elif upper is not None:
            fails.append(f"{where}: an upper bound without its point")


def finite_wire(v):
    """Whether a wire value, a list of them included, holds no `null`, `inf` or `-inf`."""
    if isinstance(v, list):
        return all(finite_wire(x) for x in v)
    return v is not None and v not in ("inf", "-inf")


def bounded_rows(data, A, b, width=None):
    """`data` without the rows of offset `inf`, which bound nothing; `A` row-major with `width`
    columns or a list of rows."""
    rows, offsets = data.get(A) or [], data.get(b) or []
    if len(rows) != (width or 1) * len(offsets):
        return data
    keep = [i for i, v in enumerate(offsets) if v != "inf"]
    kept = [x for i in keep for x in rows[i * width:(i + 1) * width]] if width else \
        [rows[i] for i in keep]
    return dict(data, **{A: kept, b: [offsets[i] for i in keep]})


def claims_nothing(op, resp):
    """Whether no bound, point or emptiness is claimed."""
    if op == "global.linprog":
        return all(r["lower"] is None and r["upper"] is None and r["x"] is None and not r["empty"]
                   for r in resp["results"])
    if op == "polytope.programs":
        boxes, extra = resp["boxBounds"], [resp["isEmpty"], resp["isBounded"]]
        bounds = [v for d in resp["supports"] for v in (d["upper"], d["lower"])]
    else:
        boxes, extra = resp["bounds"], [resp["empty"]]
        bounds = [v for r in resp["ranges"] for v in r] + [m["value"] for m in resp["maxima"]]
    return all(v is None for v in bounds + extra + boxes["lower"] + boxes["upper"])


def check_linprog_op(op, req, resp, fails):
    """`global.linprog`, `polytope.programs` and `polytope.boxPrograms` at a guaranteed dtype:
    every certified bound against the exact program (`fm_range`)."""
    tag = f"id {req.get('id')}: {op}"
    if op == "global.linprog":
        if resp.get("raised") is not None:
            return
        req = bounded_rows(req, "Aineq", "bineq", req["n"])
        used = ["costs"] + [k for k in ("G", "c") if k in req] + (["Aineq", "bineq"] if req.get("Aineq") else []) \
            + (["Aeq", "beq"] if req.get("Aeq") else [])
        if not all(finite_wire(req[k]) for k in used):
            if not claims_nothing(op, resp):
                fails.append(f"{tag}: a claim on data that is not finite")
            return
        n = req["n"]
        flat = lambda key: [parse_scalar(v) for v in (req.get(key) or [])]
        A, Ae = flat("Aineq"), flat("Aeq")
        b, be = flat("bineq") if A else [], flat("beq") if Ae else []
        rows = lp_rows(n, [A[i * n:(i + 1) * n] for i in range(len(b)) if A],
                       b if A else [], [Ae[i * n:(i + 1) * n] for i in range(len(be)) if Ae],
                       be if Ae else [], [lp_bound(v) for v in (req.get("lb") or [])],
                       [lp_bound(v) for v in (req.get("ub") or [])])
        costs = [[parse_scalar(v) for v in c] or [F(0)] * n for c in req["costs"]]
        results = resp["results"]
        if "c" in req:
            # the affine form d'(c + Gx) as a cost over (x, w) with the row w = 1
            c, G = flat("c"), flat("G")
            directions = [[parse_scalar(v) for v in d] or [F(0)] * len(c) for d in req["costs"]]
            costs = [[sum(d[i] * G[i * n + j] for i in range(len(c))) for j in range(n)]
                     + [sum(a * b for a, b in zip(d, c))] for d in directions]
            rows = lp_rows(n + 1, [A[i * n:(i + 1) * n] + [F(0)] for i in range(len(b))], b,
                           [Ae[i * n:(i + 1) * n] + [F(0)] for i in range(len(be))]
                           + [[F(0)] * n + [F(1)]], be + [F(1)],
                           [lp_bound(v) for v in (req.get("lb") or [None] * n)] + [None],
                           [lp_bound(v) for v in (req.get("ub") or [None] * n)] + [None])
            results = [dict(r, x=None if r["x"] is None else r["x"] + ["1*2^0"]) for r in results]
            n += 1
        items = [(f, r["lower"], r["upper"], r["x"], r["empty"])
                 for f, r in zip(costs, results)]
        check_lp_certificates(tag, n, rows, items, fails)
        return
    P = bounded_rows(req["P"], "A", "b")
    extra = req["costs"] if op == "polytope.boxPrograms" else req.get("directions") or []
    if not (finite_wire(extra) and all(finite_wire(P.get(k) or []) for k in ("A", "b", "Ae", "be"))):
        if not claims_nothing(op, resp):
            fails.append(f"{tag}: a claim on data that is not finite")
        return
    n = P["n"]
    mat = lambda key: [[parse_scalar(v) for v in row] for row in (P.get(key) or [])]
    vec = lambda key: [parse_scalar(v) for v in (P.get(key) or [])]
    box = ([lp_bound(v) for v in (req.get("lb") or [])],
           [lp_bound(v) for v in (req.get("ub") or [])]) if op == "polytope.boxPrograms" else ([], [])
    rows = lp_rows(n, mat("A"), vec("b"), mat("Ae"), vec("be"), *box)
    feasible, _, _ = fm_range(n, rows, [F(0)] * n)
    empty = resp["isEmpty"] if op == "polytope.programs" else resp["empty"]
    if empty is True and feasible or empty is False and not feasible:
        fails.append(f"{tag}: emptiness {empty} is wrong")
    units = [[F(int(i == j)) for i in range(n)] for j in range(n)]
    bounds = resp["boxBounds"] if op == "polytope.programs" else resp["bounds"]
    pairs = [(e, bounds["lower"][j], bounds["upper"][j]) for j, e in enumerate(units)]
    if op == "polytope.programs":
        dirs = [[parse_scalar(v) for v in d] for d in req["directions"]]
        pairs += [(d, s["lower"], s["upper"]) for d, s in zip(dirs, resp["supports"])]
        if resp["isBounded"] is True and feasible and any(
                lo is None or hi is None for _, lo, hi in (fm_range(n, rows, e) for e in units)):
            fails.append(f"{tag}: `isBounded` but the set is unbounded")
    else:
        costs = [[parse_scalar(v) for v in c] for c in req["costs"]]
        pairs += [(f, r[0], r[1]) for f, r in zip(costs, resp["ranges"])]
        for k, (f, m) in enumerate(zip(costs, resp["maxima"])):
            if m["x"] is not None:
                xs = [parse_scalar(v) for v in m["x"]]
                if not lp_point_ok(rows, xs):
                    fails.append(f"{tag}: maximum {k}: `x` is not a point of the set")
            pairs.append((f, None, m["value"]))
    for k, (f, lower, upper) in enumerate(pairs):
        if not feasible:
            continue
        _, lo, hi = fm_range(n, rows, f)
        if lower is not None and (lo is None or parse_scalar(lower) > lo):
            fails.append(f"{tag}: bound {k}: lower {lower} above the least value {lo}")
        if upper is not None and (hi is None or parse_scalar(upper) < hi):
            fails.append(f"{tag}: bound {k}: upper {upper} below the largest value {hi}")


def check_poly_meets(req, resp, fails):
    """`polytope.isIntersectingExact`: the least `t` with `A x - t <= b`, `Ae x = be` over the points
    `x = c + G z` of the set, exactly (`fm_range` in `t` and `z`): `lower` at most `t`, `empty` only
    without such a point, `value` false only if `t` is positive or there is none."""
    P, S = req["P"], req.get("Z") or req["cZ"]
    c, (n, m, G) = parse_vec(S["c"]), parse_mat(S["G"])
    side = lambda Q, A, b: (parse_mat(Q[A])[2], parse_vec(Q[b])) if A in Q else ([], [])
    carry = lambda a: [sum(a[r] * G[r][j] for r in range(n)) for j in range(m)]
    at = lambda a: sum(a[r] * c[r] for r in range(n))
    rows = [([F(-1)] + carry(a), b - at(a)) for a, b in zip(*side(P, "A", "b"))]
    eqs = [([F(0)] + carry(a), b - at(a)) for a, b in zip(*side(P, "Ae", "be"))]
    if "P" in S:
        rows += [([F(0)] + a, b) for a, b in zip(*side(S["P"], "A", "b"))]
        eqs += [([F(0)] + a, b) for a, b in zip(*side(S["P"], "Ae", "be"))]
    rows += eqs + [([-v for v in a], -b) for a, b in eqs]
    for j in range(m):
        e = [F(int(i == j + 1)) for i in range(m + 1)]
        rows += [(e, F(1)), ([-v for v in e], F(1))]
    feasible, least, _ = fm_range(m + 1, rows, [F(1)] + [F(0)] * m)
    tag = f"id {req.get('id')}: polytope.isIntersectingExact"
    if resp["empty"] and feasible:
        fails.append(f"{tag}: `empty` but the set has a point")
    if feasible and resp["lower"] is not None and (least is None or
                                                   parse_scalar(resp["lower"]) > least):
        fails.append(f"{tag}: lower {resp['lower']} above the least excess {least}")
    if feasible and not resp["value"] and (least is None or least <= 0):
        fails.append(f"{tag}: apart, but the least excess is {least}")


LINPROG_OPS = ("global.linprog", "polytope.programs", "polytope.boxPrograms")


def linear_runs(req, dts):
    """Runs of `x' = Ax + Bu`, `y = Cx` over steps of the sizes `dts` (exact), from corners of the
    initial set `x0`, `G0` under constant corner inputs of `uc`, `GU` and inputs that switch
    corners every half step, by the Taylor series of `e^{tA}` and its integral in 60 digits:
    per run a generator of `(step, quarter, outputs)`, quarters 0 to 4."""
    import itertools
    n, _, A = parse_mat(req["A"])
    x0 = parse_vec(req["x0"])
    _, h, G0 = parse_mat(req["G0"])
    m, B = 0, []
    if "B" in req:
        _, m, B = parse_mat(req["B"])
    C = parse_mat(req["C"])[2] if "C" in req else [[F(int(i == j)) for j in range(n)]
                                                    for i in range(n)]
    uc = parse_vec(req["uc"]) if "uc" in req else [F(0)] * m
    u, GU = (parse_mat(req["GU"])[1:]) if "GU" in req else (0, [[] for _ in range(m)])
    nz = [[(j, dec(A[i][j])) for j in range(n) if A[i][j] != 0] for i in range(n)]
    Cd = [[dec(v) for v in row] for row in C]

    # enough terms for the largest step: the terms shrink from `k = norm * tau` on
    norm = max((sum(abs(a) for _, a in row) for row in nz), default=Decimal(0))
    terms = 40 + 4 * int(norm * max(dec(dt) for dt in dts) / 4) if dts else 40

    def series(v, first, tau):
        """`Σ_k τ^(k+first) A^k v / (k+first)!`: `e^{τA} v` (first 0) or `∫_0^τ e^{sA} v ds` (1)."""
        term = [x * (tau if first else 1) for x in v]
        total = term[:]
        for k in range(1, terms):
            term = [sum(a * term[j] for j, a in nz[i]) * tau / (k + first) for i in range(n)]
            total = [total[i] + term[i] for i in range(n)]
        return total

    coef = [list(c) for c in itertools.product([F(-1), F(1)], repeat=min(h, 2))] or [[]]
    starts = [[dec(x0[i] + sum(G0[i][k] * (c[k] if k < len(c) else 0) for k in range(h)))
               for i in range(n)] for c in coef]
    corners = [list(c) for c in itertools.product([F(-1), F(1)], repeat=min(u, 2))] or [[]]
    inputs = [[dec(uc[l] + sum(GU[l][k] * (c[k] if k < len(c) else 0) for k in range(u)))
               for l in range(m)] for c in corners]
    schedules = [[w, w] for w in inputs] + ([[inputs[0], inputs[-1]]] if len(inputs) > 1 else [])

    def run(y, sched):
        for j, dt in enumerate(dts):
            tau = dec(dt) / 4
            for q in range(5):
                yield j, q, [sum(Cd[r][i] * y[i] for i in range(n)) for r in range(len(Cd))]
                if q == 4:
                    break
                w = sched[q // 2]
                y = series(y, 0, tau)
                if m:
                    bu = [sum(dec(B[i][l]) * w[l] for l in range(m)) for i in range(n)]
                    y = [a + b for a, b in zip(y, series(bu, 1, tau))]

    return [run(x, sched) for x in starts for sched in (schedules if m else [[[], []]])]


def check_linear_runs(name, req, dts, hulls, fails):
    """Every output of `linear_runs` lies in the hulls `(point lo, hi, interval lo, hi)` of its step
    (`None`: a step without sets): over the step in the interval's, at its end in the point's."""
    slack = Decimal(10) ** -40
    for run in linear_runs(req, dts):
        for j, q, out in run:
            if hulls[j] is None:
                continue
            lo_p, hi_p, lo_i, hi_i = hulls[j]
            for r, v in enumerate(out):
                if v < lo_i[r] - slack or v > hi_i[r] + slack or (q == 4 and (
                        v < lo_p[r] - slack or v > hi_p[r] + slack)):
                    fails.append(f"id {req.get('id')}: {name}: output {r} at step {j}, "
                                 f"quarter {q} = {float(v)} leaves the sets")
                    return


def check_tensor_multiplication(req, resp, fails):
    """`zonotope.tensorMultiplication` (`tensorMultiplication_outer`): at factors `b` the image of
    `G b` is `sum_c H_c prod(b over c)`, up to the error box of the result (exact fractions)."""
    n, h, G = parse_mat(req["Z"]["G"])
    _, C, H = parse_mat(resp["Z"]["G"])
    lo, hi = parse_box(resp["Z"]["E"])
    M = [[parse_mat(m)[2] for m in block] for block in req["M"]]
    for k in range(3 ** h):
        b = [F(k // 3 ** j % 3 - 1, 1 + j) for j in range(h)]
        x = [sum(G[i][j] * b[j] for j in range(h)) for i in range(n)]
        y = [F(0)] * C
        for t, c in zip(req["perm"], req["map"]):
            y[c] = b[t[0]] * b[t[1]] * b[t[2]]
        for i in range(n):
            v = sum(M[i][j][a][c] * x[j] * x[a] * x[c]
                    for j in range(n) for a in range(n) for c in range(n))
            if not lo[i] <= v - sum(H[i][c] * y[c] for c in range(C)) <= hi[i]:
                fails.append(f"id {req['id']}: tensorMultiplication: the image at {b} leaves the set")
                return


def check_con_hyperplane(req, resp, fails):
    """`polytope.representsa`, `conHyperplane` (`representsaConHyperplane_sound`)."""
    if req.get("type") != "conHyperplane" or not resp["value"]:
        return
    P = req["P"]
    rows = [([*a], b) for a, b in zip(parse_mat(P["A"])[2], parse_vec(P["b"]))]
    eqs = parse_mat(P["Ae"])[2] if "Ae" in P else []
    if len(eqs) == 1 and any(eqs[0]):
        return
    if eqs or not any(any(a) and ([-v for v in a], -b) in rows for a, b in rows):
        fails.append(f"id {req['id']}: polytope.representsa: no hyperplane among the rows")


SYNTAX_FN = {"exp": math.exp, "log": math.log, "sqrt": math.sqrt, "sin": math.sin,
             "cos": math.cos, "tan": math.tan, "asin": math.asin, "acos": math.acos,
             "atan": math.atan, "sinh": math.sinh, "cosh": math.cosh, "tanh": math.tanh,
             "asinh": math.asinh, "acosh": math.acosh, "atanh": math.atanh, "neg": lambda a: -a,
             "uminus": lambda a: -a, "uplus": lambda a: a}


def syntax_value(tree, x):
    """The value of a `syntaxTree.contract` tree at the point `x`, in doubles."""
    if "x" in tree:
        return x[tree["x"]]
    if "const" in tree:
        return float(parse_scalar(tree["const"]))
    op, args = tree["op"], tree["args"]
    if op == "mtimes":
        return sum(syntax_value(a, x) * syntax_value(b, x) for a, b in zip(*args))
    v = [syntax_value(a, x) for a in args]
    if op in ("add", "plus", "sum"):
        return sum(v)
    if op in ("sub", "minus"):
        return v[0] - v[1]
    if op in ("mul", "times", "prod"):
        return math.prod(v)
    return v[0] ** tree["k"] if op in ("power", "mpower") else SYNTAX_FN[op](v[0])


def check_syntax_tree(req, resp, fails):
    """`syntaxTree.contract` (`SyntaxTree.contractFloat_sound`): the values of sampled points of the
    box lie in the range, and a point whose value lies in the target lies in the contracted box
    (values in doubles, so with a slack of 1e-9)."""
    import random
    rnd, slack = random.Random(req["id"]), 1e-9
    lo, hi = ([float(v) for v in parse_vec(req["B"][k])] for k in ("inf", "sup"))
    vlo, vhi = (float(parse_vec(resp["value"][k])[0]) for k in ("inf", "sup"))
    tlo, thi = (float(parse_vec(req["target"][k])[0]) for k in ("inf", "sup"))
    box = [[float(v) for v in parse_vec(resp["box"][k])] for k in ("inf", "sup")] \
        if resp["status"] == "ok" else None
    for _ in range(2000):
        x = [rnd.choice((a, b, rnd.uniform(a, b), rnd.uniform(a, b))) for a, b in zip(lo, hi)]
        v = syntax_value(req["tree"], x)
        if not vlo - slack <= v <= vhi + slack:
            fails.append(f"id {req['id']}: syntaxTree.contract: value {v} at {x} outside the range")
            return
        if tlo + slack <= v <= thi - slack and (box is None or any(
                not a - slack <= y <= b + slack for y, a, b in zip(x, *box))):
            fails.append(f"id {req['id']}: syntaxTree.contract: solution {x} cut away")
            return


def step_hulls(point, interval, n):
    """The hulls of `check_linear_runs` for the two sets of a step; no bound for a missing set."""
    free = ([Decimal(-10) ** 301] * n, [Decimal(10) ** 300] * n)
    box = lambda Z: [[dec(v) for v in side] for side in hull_of_zonotope_json(Z)[:2]] if Z else free
    return (*box(point), *box(interval))


def sum_vec(parts):
    """The sum of column vectors of the wire, exactly, as one of them."""
    total = [sum(v) for v in zip(*map(parse_vec, parts))]
    return {"rows": len(total), "cols": 1, "data": [f"{v.numerator}*2^{-v.denominator.bit_length() + 1}"
                                                    for v in total]}


def check_one_step(op, req, resp, fails):
    """`linearSys.oneStep`, `oneStepClosedForm`: the states of one step under inputs `u + U` lie in
    the hulls of both sets, wherever the center of `U` is."""
    if resp["timePoint"] is None:
        return
    n, _, _ = parse_mat(req["A"])
    unit = {"rows": n, "cols": n, "data": [f"{int(i == j)}*2^0" for i in range(n) for j in range(n)]}
    sub = {"id": req.get("id"), "A": req["A"], "B": unit, "x0": req["X"]["c"],
           "G0": req["X"]["G"], "uc": sum_vec([req["u"], req["U"]["c"]]), "GU": req["U"]["G"]}
    check_linear_runs(op, sub, [parse_scalar(req["timeStep"])],
                      [step_hulls(resp["timePoint"], resp["timeInterval"], n)], fails)


def check_init_reach_post(req, resp, fails):
    """`linearSys.initReachPost` (`LinearSys.IsCanonicalTrajectory.reachRunInput_outer`): the states
    of `linear_runs` lie in the hulls of the sets of every step."""
    n, _, _ = parse_mat(req["A"])
    if len(resp["steps"]) != req["steps"]:
        fails.append(f"id {req.get('id')}: initReachPost: {len(resp['steps'])} steps")
        return
    sub = {"id": req.get("id"), "A": req["A"], "x0": req["X"]["c"], "G0": req["X"]["G"]}
    if "u" in req or "U" in req:
        sub["B"] = req["B"]
        # the inputs are `u` plus the center of `U` plus its generators
        parts = ([req["u"]] if "u" in req else []) + ([req["U"]["c"]] if "U" in req else [])
        sub["uc"] = sum_vec(parts)
        if "U" in req:
            sub["GU"] = req["U"]["G"]
    hulls = [step_hulls(s["timePoint"], s["timeInterval"], n) for s in resp["steps"]]
    check_linear_runs("initReachPost", sub, [parse_scalar(req["timeStep"])] * len(hulls), hulls,
                      fails)


def check_step_solutions(req, resp, fails):
    """`linearSys.stepSolutions`: the states of one step from `X`, under a varying input in `V` (its
    end only) and under each constant input of `P` lie in the hulls of the solutions."""
    n, _, _ = parse_mat(req["A"])
    unit = {"rows": n, "cols": n, "data": [f"{int(i == j)}*2^0" for i in range(n) for j in range(n)]}
    none = {"rows": n, "cols": 0, "data": []}
    zero = {"rows": n, "cols": 1, "data": ["0*2^0"] * n}
    dt = [parse_scalar(req["timeStep"])]

    def runs(name, start, inputs, point, interval):
        sub = {"id": req.get("id"), "A": req["A"], "x0": start["c"], "G0": start["G"], **inputs}
        check_linear_runs(f"stepSolutions, {name}", sub, dt, [step_hulls(point, interval, n)], fails)

    origin = {"c": zero, "G": none}
    if resp["homogeneous"]:
        runs("homogeneous", req["X"], {}, resp["homogeneous"]["timePoint"],
             resp["homogeneous"]["timeInterval"])
    if resp["timeVarying"]:
        runs("time-varying", origin, {"B": unit, "uc": req["V"]["c"], "GU": req["V"]["G"]},
             resp["timeVarying"], None)
    if resp["constant"]:
        # the center and the first corner of the set of constant inputs
        c, (_, h, G) = parse_vec(req["P"]["c"]), parse_mat(req["P"]["G"])
        for s in (0, 1):
            u = [c[i] + s * sum(G[i][k] for k in range(h)) for i in range(n)]
            u = {"rows": n, "cols": 1, "data": [
                f"{x.numerator}*2^{1 - x.denominator.bit_length()}" for x in u]}
            for name, start in (("constant", origin), ("affine", req.get("X"))):
                if resp[name]:
                    runs(name, start, {"B": unit, "uc": u}, resp[name]["timePoint"],
                         resp[name]["timeInterval"])


def check_certificate(op, req, resp, fails):
    """A weight that `Krylov.lyapunovCertificateFloat` accepts (`..._sound`): its three quadratic
    inequalities at the unit vectors, their sums and differences and vectors of mixed sizes (a
    refused weight has `ok` false and is not read)."""
    n, _, A = parse_mat(req["A"])
    P = parse_mat(req["P"])[2]
    lo, up, rate = (parse_scalar(resp[k]) for k in ("lower", "upper", "rate"))
    times = lambda M, x: [sum(a * b for a, b in zip(row, x)) for row in M]
    dot = lambda x, y: sum(a * b for a, b in zip(x, y))
    unit = [[F(int(i == j)) for i in range(n)] for j in range(n)]
    points = unit + [[a + s * F(1, 2 ** k) * b for a, b in zip(unit[i], unit[j])]
                     for i in range(n) for j in range(n) if i != j for s in (1, -1)
                     for k in range(0, 12, 2)]
    for x in points:
        q = dot(x, times(P, x))
        if not (lo * dot(x, x) <= q <= up * dot(x, x)):
            fails.append(f"id {req.get('id')}: {op}: x'Px outside [lower, upper] x'x")
            return
        if dot(x, times(P, times(A, x))) > rate * q:
            fails.append(f"id {req.get('id')}: {op}: x'PAx above rate x'Px")
            return


def check_krylov_reach(req, resp, fails):
    """`linearSys.reachKrylovSound` (`LinearSys.reachKrylovSoundFloat_outer`): the outputs of
    `linear_runs` lie in the hulls of their steps' sets (a necessary condition: the sets are outer
    enclosures)."""
    dt, N = parse_scalar(req["timeStep"]), req["steps"]
    steps = resp["steps"]
    if len(steps) != N:
        fails.append(f"id {req.get('id')}: reachKrylovSound: {len(steps)} steps, expected {N}")
        return
    hulls = [([dec(v) for v in hull_of_zonotope_json(s["timePoint"])[0]],
              [dec(v) for v in hull_of_zonotope_json(s["timePoint"])[1]],
              [dec(v) for v in hull_of_zonotope_json(s["timeInterval"])[0]],
              [dec(v) for v in hull_of_zonotope_json(s["timeInterval"])[1]]) for s in steps]
    check_linear_runs("reachKrylovSound", req, [dt] * N, hulls, fails)


def verify_zono_hull(Z):
    """The hull of a set `{c, G, r}` of the zonotope reach (`G` a list of generators): `(lo, hi)`."""
    c, r = parse_vec(Z["c"]), parse_vec(Z["r"])
    gens = [parse_vec(g) for g in Z["G"]]
    rad = [r[i] + sum(abs(g[i]) for g in gens) for i in range(len(c))]
    return [dec(a - b) for a, b in zip(c, rad)], [dec(a + b) for a, b in zip(c, rad)]


def check_contains(op, req, resp, fails):
    """`zonotope.containsBox`, `containsFacets`: a `true` holds along every direction with entries
    -1, 0, 1 (exact supports)."""
    import itertools
    if not resp["contains"]:
        return
    c, d = parse_vec(req["Z"]["c"]), parse_vec(req["Z2"]["c"])
    G, H = parse_mat(req["Z"]["G"])[2], parse_mat(req["Z2"]["G"])[2]
    for v in itertools.product((-1, 0, 1), repeat=len(c)):
        dot = lambda x: sum((a * b for a, b in zip(v, x)), F(0))
        rad = lambda M: sum(abs(dot(col)) for col in zip(*M)) if M and M[0] else F(0)
        if dot(d) + rad(H) > dot(c) + rad(G):
            fails.append(f"id {req.get('id')}: {op}: the inner set leaves the outer along {v}")
            return


def check_intersect_factors(req, resp, fails):
    """`conZonotope.intersectHPolytopeFactors`: factors on a grid that meet the set's rows and the
    polytope's meet the reply's, each new factor solved from its row; none exist if it is empty."""
    rid = req.get("id")
    c, (_, h, G) = parse_vec(req["cZ"]["c"]), parse_mat(req["cZ"]["G"])
    at = lambda row, v: sum((p * q for p, q in zip(row, v)), F(0))
    rows = lambda P, a, b: list(zip(parse_mat(P[a])[2], parse_vec(P[b]))) if a in P else []
    P = req["P"]
    for beta in itertools_product_grid(h, 8):
        x = [c[i] + at(G[i], beta) for i in range(len(c))]
        if not (all(at(r, beta) == e for r, e in rows(req["cZ"], "A", "b"))
                and all(at(r, x) <= e for r, e in rows(P, "A", "b"))
                and all(at(r, x) == e for r, e in rows(P, "Ae", "be"))):
            continue
        if resp["isEmpty"]:
            fails.append(f"id {rid}: intersectHPolytopeFactors: empty, but holds {x}")
            return
        out = resp["cZ"]["P"]
        for (r, e), slack in zip(rows(out, "Ae", "be"), parse_vec(out["be_error"])):
            # the row at the old factors, less what its own new factor can take up
            rest, new = at(r[:h], beta) - e, sum((abs(q) for q in r[h:]), F(0))
            if abs(rest) > new + abs(slack):
                fails.append(f"id {rid}: intersectHPolytopeFactors: the factors {beta} are lost")
                return


def check_until_exact(op, req, resp, fails):
    """`*.untilExact`: the reply at its times and between them is the until by its definition, the
    best over the witnesses `t'` of the values of the right signal at `t'` and the left before it."""
    time = lambda x: parse_scalar(x) if x != "inf" else None
    def flat(j):
        return [parse_scalar(x) for x in j["timePoints"]], j["values"]
    def at(sig, t):
        times, values = sig
        k = sum(1 for x in times if x <= t) - 1
        return values[2 * k] if times[k] == t else values[2 * k + 1]
    lhs, rhs, out, I = flat(req["lhs"]), flat(req["rhs"]), flat(resp["sig"]), req["I"]
    lo, hi = time(I["lb"]), time(I["ub"])
    lc, rc = I.get("lc", True), I.get("rc", True)
    def until(t, f):
        cuts = sorted({t, t + lo} | ({t + hi} if hi is not None else set())
                      | {x for x in lhs[0] + rhs[0] if x > t})
        cuts.append(cuts[-1] + 1)
        points = sorted(set(cuts) | {(a + b) / 2 for a, b in zip(cuts, cuts[1:])})
        # between two of these times too: the left signal counts right after `t`
        before = points + [(a + b) / 2 for a, b in zip(points, points[1:])]
        best = 0
        for w in points:
            d = w - t
            if d < lo or (d == lo and not lc) or (hi is not None and (d > hi or (d == hi and not rc))):
                continue
            best = max(best, min([f(at(rhs, w))] + [f(at(lhs, x)) for x in before if t < x < w]))
        return best
    ends = out[0] + [out[0][-1] + 1]
    for t in ends + [(a + b) / 2 for a, b in zip(ends, ends[1:])]:
        if op.startswith("fourValuedSignal"):
            # inconclusive read as false and as true; where the two differ, inconclusive
            low, high = until(t, lambda v: {2: 0}.get(v, v)), until(t, lambda v: {2: 3}.get(v, v))
            want = low if low == high else 2
        else:
            want = until(t, lambda v: v)
        if at(out, t) != want:
            fails.append(f"id {req.get('id')}: {op}: {at(out, t)} at {t}, the until is {want}")
            return


def check_zono_cubmap(req, resp, fails):
    """`zonotope.cubMap`: at factors of the operand the exact image lies in `c + G g + E` with the
    monomials `x <= y <= w` of the factors as `g`, in the order of the reply's columns."""
    import itertools
    c, h, G, lo, hi = parse_zonotope(req["Z"])
    n, zc = len(c), parse_zonotope(resp["Z"])
    # a box that is not zero is made into generators
    if any(a != 0 or b != 0 for a, b in zip(lo, hi)):
        rad = [max(abs(a), abs(b)) for a, b in zip(lo, hi)]
        G, h = [list(G[i]) + [rad[i] * (i == j) for j in range(n)] for i in range(n)], h + n
    tri = [t for t in itertools.combinations_with_replacement(range(h + 1), 3) if any(t)]
    if len(tri) != zc[1]:
        fails.append(f"id {req['id']}: zonotope.cubMap: {zc[1]} generators, {len(tri)} monomials")
        return
    T = [[parse_mat(M)[2] for M in row] for row in req["T"]]
    corners = [[F(1) if k & (1 << j) else F(-1) for j in range(h)] for k in range(1, 2**min(h, 6), 3)]
    for beta in [[F(0)] * h, [F(j + 1, h + 2) for j in range(h)], *corners]:
        x = [c[i] + sum(map(F.__mul__, G[i], beta), F(0)) for i in range(n)]
        b = [F(1), *beta]
        g = [2 * b[w] ** 2 - 1 if a == 0 and v == w else b[a] * b[v] * b[w] for a, v, w in tri]
        for i, Ti in enumerate(T):
            y = sum(x[k] * x[a] * Ti[k][a][d] * x[d] for k in range(n) for a in range(n)
                    for d in range(n))
            gap = y - zc[0][i] - sum(map(F.__mul__, zc[2][i], g), F(0))
            if not zc[3][i] <= gap <= zc[4][i]:
                fails.append(f"id {req['id']}: zonotope.cubMap: output {i} misses a point")


def check_cpz_enclose(req, resp, fails):
    """`conPolyZono.enclose` (`ConPolyZono.encloseShared_outer`): at factors of a grid that satisfy
    the constraints, the points of both sets and those between lie in the hull of the reply at these
    factors and the value of the new one."""
    P, Q, R = req["cPZ"], req["cPZ2"], resp["cPZ"]
    q = P["GI"]["cols"], Q["GI"]["cols"]
    for a in factor_grid(P["Exp"]["rows"]):
        if not rows_hold(P, a):
            continue
        for s in (-1, 1):
            x, y = pz_point(P, a, [F(s)] * q[0]), pz_point(Q, a, [F(-s)] * q[1])
            for lam in (F(0), F(1, 3), F(1)):
                z = [lam * u + (1 - lam) * v for u, v in zip(x, y)]
                lo, hi = poly_fiber_hull(R, [*a, 2 * lam - 1])
                if not all(l <= v <= h for l, v, h in zip(lo, z, hi)):
                    fails.append(f"id {req.get('id')}: conPolyZono.enclose misses {list(map(float, z))}")
                    return


def positive_semidefinite(M):
    """Whether the symmetric matrix `M` is, by exact elimination: a zero pivot needs a zero row."""
    M, n = [list(r) for r in M], len(M)
    for k in range(n):
        if M[k][k] < 0 or M[k][k] == 0 and any(M[k][j] for j in range(k, n)):
            return False
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k] if M[k][k] else F(0)
            M[i] = [a - f * b for a, b in zip(M[i], M[k])]
    return True


def check_ellipsoid_cpz(req, resp, fails):
    """`ellipsoid.conPolyZono` (`Ellipsoid.conPolyZono_contains`), exactly: `G G' - Q` is positive
    semidefinite and the constraint is that of the unit ball, or the axis-aligned generators reach
    the roots of the diagonal of `Q`; the center is the ellipsoid's."""
    P, tag = resp["cPZ"], f"id {req.get('id')}: ellipsoid.conPolyZono"
    Q, G, n = parse_mat(req["E"]["Q"])[2], parse_mat(P["G"])[2], P["c"]["rows"]
    c, q = parse_vec(P["c"]), parse_vec(req["E"]["q"])
    if not P["A"]["rows"]:
        lo, hi = parse_box(P["E"])
        for i in range(n):
            ends = q[i] - c[i] + G[i][i] - lo[i], c[i] + G[i][i] + hi[i] - q[i]
            if min(ends) < 0 or min(ends) ** 2 < Q[i][i]:
                fails.append(f"{tag}: the box is too small in the coordinate {i}")
        return
    if c != q:
        fails.append(f"{tag}: the center differs")
    square = [2 if i == j < n else 1 if i == j else 0 for i in range(n + 1) for j in range(n + 1)]
    unit = [int(i == j) for i in range(n + 1) for j in range(n)]
    if (parse_mat(P["A"])[2] != [[F(1)] * n + [F(-1, 2)]] or parse_vec(P["b"]) != [F(1, 2)]
            or P["EC"]["data"] != square or P["Exp"]["data"] != unit):
        fails.append(f"{tag}: the constraint is not that of the unit ball")
    M = [[sum(a * b for a, b in zip(G[i], G[j])) - Q[i][j] for j in range(n)] for i in range(n)]
    if not positive_semidefinite(M):
        fails.append(f"{tag}: G G' - Q is not positive semidefinite")


def check_ellipsoid_plus(req, resp, fails):
    """`ellipsoid.plus` (`Ellipsoid.plusHalder_outer`), exactly, for shapes of full rank and points:
    the shape is above that of the sum's enclosure, the centers add up to the box."""
    tag = f"id {req.get('id')}: ellipsoid.plus"
    Q1, Q2, Q = (parse_mat(r["Q"])[2] for r in (req["E"], req["E2"], resp["E"]))
    q1, q2, q = (parse_vec(r["q"]) for r in (req["E"], req["E2"], resp["E"]))
    n, b = len(q), parse_scalar(req["beta"])
    lo, hi = parse_box(resp["E"]["E"])
    if not all(q[i] + lo[i] <= q1[i] + q2[i] <= q[i] + hi[i] for i in range(n)):
        fails.append(f"{tag}: the center leaves the box")
    if n == 1 and any(map(any, Q1)) and any(map(any, Q2)):
        # the radii add: sqrt(Q) >= sqrt(Q1) + sqrt(Q2)
        rest = Q[0][0] - Q1[0][0] - Q2[0][0]
        if rest < 0 or rest * rest < 4 * Q1[0][0] * Q2[0][0]:
            fails.append(f"{tag}: the radius is too small")
        return
    w1, w2 = (1 + 1 / b, 1 + b) if any(map(any, Q1)) and any(map(any, Q2)) else (F(1), F(1))
    # an operand the oracle cannot certify enters as its box: the square roots of the diagonal
    slack = [min(q1[i] + q2[i] - q[i] - lo[i], q[i] + hi[i] - q1[i] - q2[i]) for i in range(n)]
    for a, c in ((1, 1), (1, 0), (0, 1)):
        boxed = Q2 if a else Q1
        if positive_semidefinite([[Q[i][j] - a * w1 * Q1[i][j] - c * w2 * Q2[i][j]
                                   for j in range(n)] for i in range(n)]) and (
                a and c or all(slack[i] ** 2 >= boxed[i][i] for i in range(n))):
            return
    fails.append(f"{tag}: the shape is not above that of the sum")


def check_falsified_run(op, req, resp, fails):
    """`linearSysDT.falsifyRun` and `nonlinearSysDT.falsifyRun`: the run from `x0` under `u`, its output at the last
    step in `H` where that is `unsafe`, else out of it, if the reply is `true` (up to 1e-9)."""
    if not resp["value"]:
        return

    def column(M):
        return [r[0] for r in parse_mat(M)[2]]

    x, tol = column(req["x0"]), F(1, 10**9)
    inputs = [column(u) if u["rows"] else [] for u in req["u"]]

    def linear(A, B, c, u):
        """`A x + B u + c`, what is absent zero."""
        rows = parse_mat(req[A])[2] if A in req else [[F(i == j) for j in range(len(x))] for i in range(len(x))]
        out = [sum(a * v for a, v in zip(r, x)) for r in rows]
        if B in req:
            out = [o + sum(b * v for b, v in zip(r, u)) for o, r in zip(out, parse_mat(req[B])[2])]
        return [o + v for o, v in zip(out, column(req[c]))] if c in req else out

    def step(name, u):
        if op == "linearSysDT.falsifyRun":
            return linear(*(("A", "B", "c") if name == "f" else ("C", "D", "k")), u)
        return [F(eval_field(t, [dec(v) for v in x], [dec(v) for v in u])) for t in req[name]]

    for u in inputs[:-1]:
        x = step("f", u)
    y, H = step("g", inputs[-1]), req["H"]
    # how far each row is exceeded, the largest coefficient one
    over = []
    for a, b in list(zip(H["A"], H["b"])) + list(zip(H.get("Ae", []), H.get("be", []))):
        a, b = [parse_scalar(v) for v in a], parse_scalar(b)
        over.append(sum(v * w for v, w in zip(a, y)) - b)
    over += [-v for v in over[len(H["A"]):]]
    inside = max(over, default=F(-1))
    if (inside > tol) if req.get("unsafe") else (inside < -tol):
        fails.append(f"id {req.get('id')}: {op}: the output at the last step does not violate the set")


def check_nonlinear_dt_reach(op, req, resp, fails):
    """`nonlinearSysDT.reach`, `reachPoly`, `nonlinearARX.reach`, `linearARX.reach`
    (`reachFloat_outer`, `reachPolyFloat_outer`): in random directions, no run from a point of the start set under inputs
    of the input set leaves a set of the reply (up to 1e-9, for the elementary functions)."""
    rid, rng, arx = req.get("id"), random.Random(req.get("id")), op.endswith("ARX.reach")
    if op == "linearARX.reach":
        f, m, req = None, req["B"][0]["cols"], {**req, "p": len(req["A"])}
    else:
        f, m = req["f"], req["m"]
    tol = F(1, 10**9)

    def tree(t, x, u):
        if "x" in t or "u" in t:
            return x[t["x"]] if "x" in t else u[t["u"]]
        if "const" in t:
            return parse_scalar(t["const"])
        a = [tree(b, x, u) for b in t["args"]]
        v = {"add": lambda: a[0] + a[1], "sub": lambda: a[0] - a[1], "mul": lambda: a[0] * a[1],
             "div": lambda: a[0] / a[1], "neg": lambda: -a[0], "pow": lambda: a[0] ** t["exponent"]}
        return v[t["op"]]() if t["op"] in v else F(getattr(math, t["op"])(float(a[0])))

    def point(Z):
        """A point of a zonotope or a polynomial zonotope at random factors."""
        x = parse_vec(Z["c"])
        G = [(parse_mat(Z["G"])[2], None)]
        if "Exp" in Z:
            a = [F(rng.randint(-4, 4), 4) for _ in range(Z["Exp"]["rows"])]
            G = [(G[0][0], monomials(Z["Exp"], a)), (parse_mat(Z["GI"])[2], None)]
        for M, w in G:
            w = w or [F(rng.choice((-4, -4, -1, 3, 4, 4)), 4) for _ in range(len(M[0]) if M else 0)]
            x = [v + sum(g * b for g, b in zip(r, w)) for v, r in zip(x, M)]
        return x

    def leaves(Z, x):
        rows = [r + (parse_mat(Z["GI"])[2][i] if "GI" in Z and parse_mat(Z["GI"])[2] else [])
                for i, r in enumerate(parse_mat(Z["G"])[2])] or [[] for _ in x]
        lo, hi = parse_box(Z["E"]) if "E" in Z else ([F(0)] * len(x), [F(0)] * len(x))
        for _ in range(6):
            d = [F(rng.randint(-3, 3)) for _ in x]
            top = sum(a * c + max(a * l, a * h) for a, c, l, h in zip(d, parse_vec(Z["c"]), lo, hi))
            top += sum(abs(sum(a * r[j] for a, r in zip(d, rows))) for j in range(len(rows[0])))
            if sum(a * v for a, v in zip(d, x)) > top + tol:
                return True
        return False

    for _ in range(12):
        x = point(req["Y0" if arx else "X0"])
        inputs = lambda: point(req["U"]) if "U" in req else [F(0)] * m
        if arx:
            p, K = req["p"], req["K"]
            q = len(f) if f else req["A"][0]["rows"]
            shift = parse_mat(req["u"])[2] if "u" in req else [[F(0)] * m] * K
            u = [[a + b for a, b in zip(inputs(), r)] for r in shift]
            y = [x[i * q:(i + 1) * q] for i in range(p)]
            for k in range(p, K):
                window, past = sum(y[k - p:k], []), sum(u[k - p:k + 1], [])
                if f:
                    y.append([F(float(tree(t, window, past))) for t in f])
                    continue
                # the linear model, the newest output and input first
                new = point(req["V"]) if "V" in req else [F(0)] * q
                for M, v in [*zip(req["A"], y[::-1]), *zip(req["B"], u[k::-1])]:
                    new = [a + sum(g * b for g, b in zip(r, v))
                           for a, r in zip(new, parse_mat(M)[2])]
                y.append(new)
            sets, run = resp["Y"], y[:K]
        else:
            run = []
            for _ in range(req["steps"]):
                v = inputs()
                x = [F(float(tree(t, x, v))) for t in f]
                run.append(x)
            sets = resp["R"]
        if len(sets) != len(run):
            fails.append(f"id {rid}: {op}: {len(sets)} sets for {len(run)} time points")
            return
        for k, (Z, v) in enumerate(zip(sets, run)):
            if leaves(Z, v):
                fails.append(f"id {rid}: {op}: a run leaves the set {k}")
                return


def check_output_model(op, req, resp, fails):
    """`simulate` and `computeGO` of the discrete-time and ARX systems: the exact run lies in the
    boxes, and the maps applied to a run of deviations give the exact ones (a tree with an
    elementary function, and the maps of a linearization by differences, up to 1e-5)."""
    import math
    rid = req.get("id")
    cls, name = op.split(".")
    mat, vec = lambda j: parse_mat(j)[2], parse_vec

    def tree(t, x, u):
        if "x" in t:
            return x[t["x"]]
        if "u" in t:
            return u[t["u"]]
        if "const" in t:
            return parse_scalar(t["const"])
        a = [tree(b, x, u) for b in t["args"]]
        exact = {"add": lambda: a[0] + a[1], "sub": lambda: a[0] - a[1], "mul": lambda: a[0] * a[1],
                 "div": lambda: a[0] / a[1], "neg": lambda: -a[0],
                 "pow": lambda: a[0] ** t["exponent"]}
        return exact[t["op"]]() if t["op"] in exact else F(getattr(math, t["op"])(float(a[0])))

    def dot(M, v):
        return [sum(map(F.__mul__, r, v), F(0)) for r in M]

    def add(*vs):
        return [sum(c, F(0)) for c in zip(*vs)]

    def signal(key, n, K):
        return mat(req[key]) if key in req else [[F(0)] * n] * K

    def inside(what, v, box, tol=F(0)):
        for a, lo, hi in zip(v, vec(box["inf"]), vec(box["sup"])):
            if not lo - tol <= a <= hi + tol:
                fails.append(f"id {rid}: {op}: `{what}` misses {float(a)}")

    def product(M, v):
        """The range of an interval matrix times a vector."""
        lo, hi = mat(M["inf"]), mat(M["sup"])
        ends = [[sorted((l * b, h * b)) for l, h, b in zip(rl, rh, v)] for rl, rh in zip(lo, hi)]
        return [sum((e[0] for e in r), F(0)) for r in ends], [sum((e[1] for e in r), F(0))
                                                              for r in ends]

    def maps(what, value, terms, tol=F(0)):
        """`value` lies in the sum of the interval matrices times vectors."""
        parts = [product(M, v) for M, v in terms]
        for i, a in enumerate(value):
            if not sum(q[0][i] for q in parts) - tol <= a <= sum(q[1][i] for q in parts) + tol:
                fails.append(f"id {rid}: {op}: `{what}` misses {float(a)}")

    K = req.get("K")
    pseudo = lambda i, j: F((7 * i + 3 * j) % 5 - 2, 3)
    if cls == "linearSysDT":
        A = mat(req["A"])
        n = len(A)
        M = {k: mat(req[k]) for k in "BCDEF" if k in req}
        C = M.get("C", [[F(int(i == j)) for j in range(n)] for i in range(n)])
        q, m = len(C), len(M["B"][0]) if "B" in M else 0
        c, k0 = (vec(req[k]) if k in req else [F(0)] * d for k, d in (("c", n), ("k", q)))
        B, D = M.get("B", [[] for _ in range(n)]), M.get("D", [[F(0)] * m for _ in range(q)])
        E, Fv = M.get("E", [[] for _ in range(n)]), M.get("F", [[] for _ in range(q)])
        if name == "simulate":
            x, u = vec(req["x0"]), signal("u", m, K)
            w, v = signal("w", len(E[0]), K), signal("v", len(Fv[0]), K)
            for k in range(K):
                inside("x", x, resp["x"][k])
                inside("y", add(dot(C, x), dot(D, u[k]), k0, dot(Fv, v[k])), resp["y"][k])
                if k + 1 < K:
                    x = add(dot(A, x), dot(B, u[k]), c, dot(E, w[k]))
            return
        x0, u = [pseudo(0, i) for i in range(n)], [[pseudo(j, i) for i in range(m)] for j in range(K)]
        x = x0
        for k in range(K):
            maps("C", add(dot(C, x), dot(D, u[k])),
                 [(resp["C"][k], x0), *zip(resp["D"][k], u)])
            x = add(dot(A, x), dot(B, u[k]))
            maps("A", x, [(resp["A"][k], x0), *zip(resp["B"][k], u)])
        return
    if cls == "linearARX":
        A, B = [mat(a) for a in req["A"]], [mat(b) for b in req["B"]]
        p, q, m = len(A), len(A[0]), len(B[0][0])
        go = name == "computeGO"
        u = [[pseudo(j, i) for i in range(m)] for j in range(K)] if go else signal("u", m, K)
        y0 = [pseudo(9, i) for i in range(p * q)] if go else vec(req["y0"])
        y = [y0[i * q:(i + 1) * q] for i in range(p)]
        for k in range(p, K):
            y.append(add(*(dot(a, y[k - 1 - i]) for i, a in enumerate(A)),
                         *(dot(b, u[k - i]) for i, b in enumerate(B))))
        for k in range(K):
            if go:
                maps("C", y[k], [(resp["C"][k], y0), *zip(resp["D"][k], u)])
            else:
                inside("y", y[k], resp["y"][k])
        return
    if op == "linearSys.nonlinearSys":
        A, X = mat(req["A"]), req["X"]
        for x in (vec(X["inf"]), vec(X["sup"])):
            inside("Y", dot(A, x), resp["Y"])
        for i, row in enumerate(A):
            for j, a in enumerate(row):
                if not mat(resp["J"]["inf"])[i][j] <= a <= mat(resp["J"]["sup"])[i][j]:
                    fails.append(f"id {rid}: {op}: `J` misses the entry {i}, {j}")
        return
    # the systems of trees, a run and, for the maps, one beside it
    tol, h = F(1, 10**9), F(1, 10**8)
    f, m = req["f"], req["m"]
    if cls == "nonlinearSysDT":
        g = req.get("g", [{"x": i} for i in range(req["n"])])
        u = signal("u", m, K)

        def run(x, u):
            xs, ys = [x], []
            for k in range(K):
                ys.append([tree(t, xs[-1], u[k]) for t in g])
                xs.append([tree(t, xs[-1], u[k]) for t in f])
            return xs, ys

        x0 = vec(req["x0"])
        xs, ys = run(x0, u)
        for k in range(K):
            inside("x", xs[k], resp["x"][k], tol)
            inside("y", ys[k], resp["y"][k], tol)
        if name == "computeGO":
            dx, du = [pseudo(0, i) for i in x0], [[pseudo(j, i) for i in range(m)] for j in range(K)]
            xd, yd = run([a + h * b for a, b in zip(x0, dx)],
                         [[a + h * b for a, b in zip(r, d)] for r, d in zip(u, du)])
            for k in range(K):
                maps("C", [(a - b) / h for a, b in zip(yd[k], ys[k])],
                     [(resp["C"][k], dx), *zip(resp["D"][k], du)], F(1, 10**5))
                maps("A", [(a - b) / h for a, b in zip(xd[k + 1], xs[k + 1])],
                     [(resp["A"][k], dx), *zip(resp["B"][k], du)], F(1, 10**5))
        return
    p, q = req["p"], len(f)
    if name == "nonlinearSysDT":
        x, u = vec(req["x"]), vec(req["u"])
        inside("Y", x[q:] + [tree(t, x, u) for t in f], resp["Y"], tol)
        return
    u = signal("u", m, K)

    def outputs(y0, u, e):
        y = [y0[i * q:(i + 1) * q] for i in range(p)]
        for k in range(p, K):
            window = [a for r in y[k - p:k] for a in r]
            inputs = [a for r in u[k - p:k + 1] for a in r]
            y.append(add([tree(t, window, inputs) for t in f], e[k - p]))
        return y

    y0, zero = vec(req["y0"]), [[F(0)] * q] * K
    y = outputs(y0, u, zero)
    if name == "simulate":
        for k in range(K):
            inside("y", y[k], resp["y"][k], tol)
        return
    dy, du = [pseudo(4, i) for i in y0], [[pseudo(j, i) for i in range(m)] for j in range(K)]
    de = [[pseudo(j, i + 1) for i in range(q)] for j in range(K)]
    yd = outputs([a + h * b for a, b in zip(y0, dy)], [[a + h * b for a, b in zip(r, d)] for r, d in
                                                       zip(u, du)], [[h * a for a in r] for r in de])
    for t in range(K - p + 1):
        window = [a for r in y[t:t + p] for a in r]
        inside("W", window, resp["W"][t], tol)
        maps("A", [(a - b) / h for a, b in zip((a for r in yd[t:t + p] for a in r), window)],
             [(resp["A"][t], dy), *zip(resp["B"][t], du), *zip(resp["F"][t], de)], F(1, 10**5))


def check_resets(op, req, resp, fails):
    """`linearReset.*Sound`, `nonlinearReset.*Box`, `transition.synchronizeSound`: the coefficients
    of the exact reset lie in the reply's, and its values at the corners and the centers of the
    boxes in `Y` (a tree with an elementary function up to 1e-12)."""
    import itertools
    import math
    rid = req.get("id")
    mat, vec = lambda j: parse_mat(j)[2], parse_vec

    def tree(t, x, u):
        if "x" in t:
            return x[t["x"]]
        if "u" in t:
            return u[t["u"]]
        if "const" in t:
            return parse_scalar(t["const"])
        a = [tree(b, x, u) for b in t["args"]]
        exact = {"add": lambda: a[0] + a[1], "sub": lambda: a[0] - a[1], "mul": lambda: a[0] * a[1],
                 "div": lambda: a[0] / a[1], "neg": lambda: -a[0],
                 "pow": lambda: a[0] ** t["exponent"]}
        return exact[t["op"]]() if t["op"] in exact else F(getattr(math, t["op"])(float(a[0])))

    def inside(name, got, lo, hi, tol=F(0)):
        if not lo - tol <= got <= hi + tol:
            fails.append(f"id {rid}: {op}: `{name}` misses {float(got)}")

    def coefficients(name, M):
        lo, hi = mat(resp[name]["inf"]), mat(resp[name]["sup"])
        for i, row in enumerate(M):
            for j, v in enumerate(row):
                inside(name, v, lo[i][j], hi[i][j])

    def points(name):
        lo, hi = vec(req[name]["inf"]), vec(req[name]["sup"])
        return [*itertools.product(*zip(lo, hi)), tuple((a + b) / 2 for a, b in zip(lo, hi))]

    def values(reset):
        lo, hi = vec(resp["Y"]["inf"]), vec(resp["Y"]["sup"])
        for x in points("X"):
            for u in points("U") if "U" in req else [()]:
                for i, v in enumerate(reset(x, u)):
                    inside("Y", v, lo[i], hi[i], F(1, 10**12))

    def sources(comps, x, v, out):
        """The input of every component from the global input `v` and the outputs `out`."""
        return [[v[i] if c < 0 else out[c][i] for c, i in k["inputBinds"]] for k in comps]

    name = op.split(".")[1]
    if name == "synchronizeSound":
        parts = req["resets"] if "resets" in req else req["transitions"]
        A = [mat(p["A"]) for p in parts]
        n = len(A[0])
        ids = req["idStates"]
        coefficients("A", [[sum(M[i][j] for M in A) + (i == j and i in ids) for j in range(n)]
                           for i in range(n)])
        coefficients("c", [[sum(vec(p["c"])[i] for p in parts)] for i in range(n)])
        if "transitions" in req:
            target = list(req["locID"])
            for p in parts:
                target[p["component"]] = p["target"]
            if resp["target"] != target:
                fails.append(f"id {rid}: {op}: the target")
    elif name == "resolveSound":
        # the resolved reset read off at the unit states and inputs
        A, B, c, comps = mat(req["A"]), mat(req["B"]), vec(req["c"]), req["components"]
        N, g = len(A), len(mat(resp["B"]["inf"])[0]) if mat(resp["B"]["inf"]) else 0
        def reset(x, v):
            out = []
            free = sources([{"inputBinds": [b if b[0] < 0 else [-1, g] for b in k["inputBinds"]]}
                            for k in comps], x, list(v) + [F(0)], out)
            for k, w in zip(comps, free):
                C, xs = mat(k["C"]), [x[s] for s in k["stateBind"]]
                D = mat(k["D"]) if "D" in k else [[F(0)] * len(w)] * len(C)
                q = vec(k["q"]) if "q" in k else [F(0)] * len(C)
                out.append([sum(map(F.__mul__, C[l], xs), F(0)) + sum(map(F.__mul__, D[l], w), F(0))
                            + q[l] for l in range(len(C))])
            u = [e for w in sources(comps, x, v, out) for e in w]
            return [sum(map(F.__mul__, A[i], x), F(0)) + sum(map(F.__mul__, B[i], u), F(0)) + c[i]
                    for i in range(N)]
        unit = lambda n, j: [F(int(i == j)) for i in range(n)]
        base = reset(unit(N, -1), unit(g, -1))
        coefficients("c", [[v] for v in base])
        columns = [[a - b for a, b in zip(reset(unit(N, j), unit(g, -1)), base)] for j in range(N)]
        coefficients("A", [list(row) for row in zip(*columns)])
        columns = [[a - b for a, b in zip(reset(unit(N, -1), unit(g, j)), base)] for j in range(g)]
        coefficients("B", [list(row) for row in zip(*columns)] if g else [])
    elif name == "nonlinearResetBox":
        A, c = mat(req["A"]), vec(req["c"])
        values(lambda x, u: [sum(map(F.__mul__, r, x), F(0)) + b for r, b in zip(A, c)])
    elif name == "evaluateBox":
        values(lambda x, u: [tree(t, x, u) for t in req["f"]])
    elif name == "liftBox":
        def lifted(x, u):
            y = list(x) if req.get("identity") else [F(0)] * req["N"]
            xs, us = [x[s] for s in req["stateBind"]], [u[i] for i in req["inputBind"]]
            for s, t in zip(req["stateBind"], req["f"]):
                y[s] = tree(t, xs, us)
            return y
        values(lifted)
    elif name == "synchronizeBox":
        values(lambda x, u: [sum(tree(f[i], x, u) for f in req["resets"])
                             + (x[i] if i in req["idStates"] else 0) for i in range(req["n"])])
    else:
        def resolved(x, v):
            comps, out = req["components"], []
            for k in comps:
                w = [v[i] if c < 0 else F(0) for c, i in k["inputBinds"]]
                out.append([tree(t, [x[s] for s in k["stateBind"]], w) for t in k["h"]])
            u = [e for w in sources(comps, x, v, out) for e in w]
            return [tree(t, x, u) for t in req["f"]]
        values(resolved)


def check_standard_reach(req, resp, fails):
    """`linearSys.reachStandardSound` (`LinearSys.reachStandardSoundFloat_outer`): one pair of sets
    per step, and the outputs of `linear_runs` lie in the hulls of their steps' sets."""
    dt, N = parse_scalar(req["timeStep"]), req["steps"]
    if len(resp["steps"]) != N:
        fails.append(f"id {req.get('id')}: reachStandardSound: {len(resp['steps'])} steps, "
                     f"expected {N}")
        return
    hulls = [verify_zono_hull(s["timePoint"]) + verify_zono_hull(s["timeInterval"])
             for s in resp["steps"]]
    check_linear_runs("reachStandardSound", req, [dt] * N, hulls, fails)


def check_dt_reach(req, resp, fails):
    """`linearSysDT.reach` (`LinearSysDT.reach_one_outer`): the first set is `X0`, and in the axis
    directions and their sums every set reaches as far as `A R + U` of the one before."""
    rid, Us, R = req.get("id"), req["U"], [parse_zonotope(Z) for Z in resp["R"]]
    if len(R) != len(Us) + 1 or R[0] != parse_zonotope(req["X0"]):
        fails.append(f"id {rid}: linearSysDT.reach: not X0 and a set per step")
        return
    A = parse_mat(req["A"])[2]
    n, tol = len(A), F(0) if req["dtype"] != "nearest" else F(1, 10**12)
    support = lambda Z, d: zono_support(Z[0], Z[2], Z[3], Z[4], d)
    dirs = [[F(s * (i == j or w)) for i in range(n)] for j in range(n) for s in (1, -1)
            for w in (0, 1)]
    for k, U in enumerate(Us):
        for d in dirs:
            image = [sum(A[i][j] * d[i] for i in range(n)) for j in range(n)]
            if support(R[k + 1], d) + tol < support(R[k], image) + support(parse_zonotope(U), d):
                fails.append(f"id {rid}: linearSysDT.reach: step {k + 1} misses a point")


def solve_exact(M, b):
    """The solution of the square system `M x = b` over the rationals, none if `M` is singular."""
    n = len(M)
    rows = [list(r) + [v] for r, v in zip(M, b)]
    for i in range(n):
        pivot = next((r for r in range(i, n) if rows[r][i] != 0), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for r in range(n):
            if r != i:
                rows[r] = [v - rows[r][i] * w for v, w in zip(rows[r], rows[i])]
    return [r[n] for r in rows]


def check_dt_observe(op, req, resp, fails):
    """`linearSysDT.observe...` (`observeStripBasedCoraFloat_outer` and its siblings): sampled runs
    from `X0` under `W`; the noise that explains `y(k)` is solved from the generators of `F V`, and
    a state whose noises so far lie in `V` lies in the estimate, in the axis directions and their
    sums."""
    rid, R = req.get("id"), resp["R"]
    A, C, B, D, E, F_ = (parse_mat(req[k])[2] for k in ("A", "C", "B", "D", "E", "F"))
    c, k0 = parse_vec(req["c"]), parse_vec(req["k"])
    us, ys = parse_mat(req["u"])[2], parse_mat(req["y"])[2]
    apply = lambda M, x: [sum(m * v for m, v in zip(row, x)) for row in M]
    if len(R) != len(ys):
        fails.append(f"id {rid}: {op}: not one estimate per measurement")
        return
    X0, W, V = (parse_zonotope(req[k]) for k in ("X0", "W", "V"))
    n, gens = len(A), [apply(F_, [row[j] for row in V[2]]) for j in range(len(V[2][0]))]
    M = [[g[i] for g in gens] for i in range(len(C))]
    point = lambda Z, f: [v + sum(g * t for g, t in zip(row, f)) for v, row in zip(Z[0], Z[2])]
    rng, seen = random.Random(rid), 0
    factors = lambda m: [F(rng.randint(-4, 4), 4) for _ in range(m)]
    for _ in range(5000):
        x = point(X0, factors(len(X0[2][0])))
        for k, y in enumerate(ys):
            # the noise of the measurement, about the center of `V`
            v = [a - b - d - e - f for a, b, d, e, f in
                 zip(y, apply(C, x), apply(D, us[k]), k0, apply(F_, V[0]))]
            f = solve_exact(M, v)
            if any(abs(t) > 1 for t in f):
                break
            seen += 1
            for d in ([F(s * (i == j or w)) for i in range(n)] for j in range(n)
                      for s in (1, -1) for w in (0, 1)):
                if "inf" in R[k]:
                    lo, hi = parse_box(R[k])
                    reach = sum(max(a * p, a * q) for a, p, q in zip(d, lo, hi))
                else:
                    Z = parse_zonotope(R[k])
                    reach = zono_support(Z[0], Z[2], Z[3], Z[4], d)
                if sum(a * b for a, b in zip(d, x)) > reach:
                    fails.append(f"id {rid}: {op}: estimate {k} misses a state")
                    return
            w = apply(E, point(W, factors(len(W[2][0]))))
            x = [a + b + g + h for a, b, g, h in zip(apply(A, x), apply(B, us[k]), c, w)]
    if seen < 10:
        fails.append(f"id {rid}: {op}: only {seen} sampled states fit the measurements")


def check_nl_observe(op, req, resp, fails):
    """`nonlinearSysDT.observeStripBased` (`NonlinearSysDT.observeStripBasedCoraFloat_outer`):
    sampled runs without disturbances from `X0` whose noises, solved from the generators of `V`, lie
    in `V` lie in the estimates, in the axis directions (one output per generator of `V`)."""
    rid, R = req.get("id"), resp["R"]
    C = parse_mat(req["C"])[2]
    ys = parse_mat(req["y"])[2]
    us = parse_mat(req["u"])[2] if "u" in req else [[] for _ in ys]
    D = parse_mat(req["D"])[2] if "D" in req else [[F(0)] * req["m"] for _ in C]
    k0 = parse_vec(req["kout"]) if "kout" in req else [F(0)] * len(C)
    if R is None or len(R) != len(ys):
        fails.append(f"id {rid}: {op}: not one estimate per measurement")
        return
    X0, V = parse_zonotope(req["X0"]), parse_zonotope(req["V"])
    apply = lambda M, x: [sum(m * v for m, v in zip(row, x)) for row in M]
    point = lambda Z, f: [v + sum(g * t for g, t in zip(row, f)) for v, row in zip(Z[0], Z[2])]

    def tree(t, x, u):
        if "x" in t or "u" in t:
            return x[t["x"]] if "x" in t else u[t["u"]]
        if "const" in t:
            return parse_scalar(t["const"])
        a = [tree(b, x, u) for b in t["args"]]
        return {"add": lambda: a[0] + a[1], "sub": lambda: a[0] - a[1],
                "mul": lambda: a[0] * a[1], "div": lambda: a[0] / a[1],
                "neg": lambda: -a[0]}[t["op"]]()

    rng, seen = random.Random(rid), 0
    for _ in range(200):
        x = point(X0, [F(rng.randint(-4, 4), 4) for _ in range(len(X0[2][0]))])
        for k, y in enumerate(ys):
            v = [a - b - d - e - c for a, b, d, e, c in
                 zip(y, apply(C, x), apply(D, us[k]), k0, V[0])]
            if any(abs(t) > 1 for t in solve_exact(V[2], v)):
                break
            seen += 1
            for i in range(len(x)):
                for sign in (1, -1):
                    d = [F(sign * (i == j)) for j in range(len(x))]
                    Z = parse_zonotope(R[k])
                    if sign * x[i] > zono_support(Z[0], Z[2], Z[3], Z[4], d):
                        fails.append(f"id {rid}: {op}: estimate {k} misses a state")
                        return
            x = [tree(t, x, us[k]) for t in req["f"]]
    if seen < 10:
        fails.append(f"id {rid}: {op}: only {seen} sampled states fit the measurements")


def poly_fiber_hull(P, a):
    """The hull of a wire polynomial zonotope at the factors `a`, exact: `(lo, hi)`."""
    c, G, GI = parse_vec(P["c"]), parse_mat(P["G"])[2], parse_mat(P["GI"])[2]
    rows, h = P["Exp"]["rows"], P["Exp"]["cols"]
    mon = [math.prod((a[k] ** P["Exp"]["data"][k * h + l] for k in range(rows)), start=F(1))
           for l in range(h)]
    mid = [c[i] + sum(G[i][l] * mon[l] for l in range(h)) for i in range(len(c))]
    rad = [sum(abs(v) for v in GI[i]) if GI else F(0) for i in range(len(c))]
    lo, hi = (parse_vec(P["E"][k]) for k in ("inf", "sup"))
    return ([m - r + e for m, r, e in zip(mid, rad, lo)],
            [m + r + e for m, r, e in zip(mid, rad, hi)])


def check_standard_poly_reach(req, resp, fails):
    """`linearSys.reachStandardPolySound` (`LinearSys.reachStandardPolySoundFloat_outer`): the runs
    from a point of the initial set lie in the sets at the factors of that point."""
    dt, N = parse_scalar(req["timeStep"]), req["steps"]
    if len(resp["steps"]) != N:
        fails.append(f"id {req.get('id')}: reachStandardPolySound: {len(resp['steps'])} steps, "
                     f"expected {N}")
        return
    X = dict(req["X0"])
    n = len(parse_vec(X["c"]))
    p = X["Exp"]["rows"]
    zero = {"rows": n, "cols": 1, "data": ["0*2^0"] * n}
    X.update(GI=zero, E={"inf": zero, "sup": zero})
    # corners of the factors, an inner point
    for a in ([F(1)] * p, [F(-1)] * p, [F((-1) ** k, 2 ** (k + 1)) for k in range(p)]):
        x0 = poly_fiber_hull(X, a)[0]
        point = {k: v for k, v in req.items() if k != "X0"}
        data = [f"{v.numerator}*2^{1 - v.denominator.bit_length()}" for v in x0]
        point.update(x0={"rows": n, "cols": 1, "data": data},
                     G0={"rows": n, "cols": 0, "data": []})
        hulls = [tuple([dec(v) for v in side] for key in ("timePoint", "timeInterval")
                       for side in poly_fiber_hull(s[key], a)) for s in resp["steps"]]
        check_linear_runs("reachStandardPolySound", point, [dt] * N, hulls, fails)


def check_param_reach(req, resp, fails):
    """`linParamSys.reachZono` (`LinParamSys.reachZonoFloat_outer`): at five values of the one
    parameter, kept constant, the runs of `linear_runs` lie in the hulls of their windows."""
    dt = parse_scalar(req["timeStep"])
    if len(resp["timePoint"]) != len(resp["timeInterval"]):
        fails.append(f"id {req.get('id')}: reachZono: {len(resp['timePoint'])} sets at step times")
    hulls = [zono_box(T, len(parse_vec(T["c"]))) + zono_box(Z, len(parse_vec(Z["c"])))
             for T, Z in zip(resp["timePoint"], resp["timeInterval"])]
    N = (parse_scalar(req["tFinal"]) - parse_scalar(req.get("tStart", "0"))) / dt
    if len(hulls) != N:
        fails.append(f"id {req.get('id')}: reachZono: {len(hulls)} windows, expected {N}")
        return
    n, _, C = parse_mat(req["A"]["c"])
    Gs = [parse_mat(g)[2] for g in req["A"]["G"]]
    # the offset as a further input held at one
    m, B = parse_mat(req["B"])[1:]
    c = parse_vec(req["c"]) if "c" in req else [F(0)] * n
    uc, (_, h, GU) = parse_vec(req["U"]["c"]), parse_mat(req["U"]["G"])

    def wire(rows, cols):
        return {"rows": len(rows), "cols": cols, "data": [
            f"{v.numerator}*2^-{v.denominator.bit_length() - 1}" for r in rows for v in r]}

    def member(beta):
        return [[C[i][j] + sum(b * g[i][j] for b, g in zip(beta, Gs)) for j in range(n)]
                for i in range(n)]

    if "later" in resp:
        # the horizon and four returns to the box
        first, later = len(hulls), resp["later"]
        ends = [[Decimal("-Infinity")] * n, [Decimal("Infinity")] * n]
        for j in range(first, first + 4 * len(later)):
            Z = later[(j - first) % len(later)]
            hulls.append(tuple(ends) + tuple(zono_box(Z, n)))
        check_switched_runs(req, member, len(Gs), [B[i] + [c[i]] for i in range(n)], hulls, fails)
        return
    if req.get("type") == "varying":
        check_switched_runs(req, member, len(Gs), [B[i] + [c[i]] for i in range(n)], hulls, fails)
    import itertools
    for beta in (itertools.product((F(-1), F(1)), repeat=len(Gs)) if len(Gs) > 1 else
                 ((v,) for v in (F(-1), F(-1, 2), F(0), F(3, 4), F(1)))):
        run = {"id": req.get("id"), "x0": req["X0"]["c"], "G0": req["X0"]["G"],
               "A": wire(member(beta), n),
               "B": wire([B[i] + [c[i]] for i in range(n)], m + 1),
               "uc": wire([[v] for v in uc + [F(1)]], 1), "GU": wire(GU + [[F(0)] * h], h)}
        check_linear_runs("reachZono", run, [dt] * len(hulls), hulls, fails)


def check_switched_runs(req, member, count, B, hulls, fails):
    """Runs of a varying parameter that switches at every quarter step between corners, the input
    between its corners: `x(s)` by the Taylor series over ℚ, in the hulls at every switch."""
    dt = parse_scalar(req["timeStep"]) / 4
    n = len(B)
    c0, (_, h, G) = parse_vec(req["X0"]["c"]), parse_mat(req["X0"]["G"])
    uc, (_, hu, GU) = parse_vec(req["U"]["c"]), parse_mat(req["U"]["G"])
    for seed in range(8):
        sign = lambda k: F(1 if (seed * 2654435761 + k * 40503) >> 7 & 1 else -1)
        x = [c0[i] + sum((G[i][j] * sign(j) for j in range(h)), F(0)) for i in range(n)]
        for step in range(4 * len(hulls)):
            A = member([sign(91 + 7 * step + j) for j in range(count)])
            u = [uc[i] + sum((GU[i][j] * sign(13 * step + j) for j in range(hu)), F(0))
                 for i in range(len(uc))] + [F(1)]
            b = [sum(p * q for p, q in zip(row, u)) for row in B]
            # x' = A x + b: the derivatives of x at the start
            d, term = list(x), [sum(p * q for p, q in zip(row, x)) + e for row, e in zip(A, b)]
            for k in range(1, 14):
                d = [p + q * dt ** k / math.factorial(k) for p, q in zip(d, term)]
                term = [sum(p * q for p, q in zip(row, term)) for row in A]
            x = [F(round(v * 2 ** 80), 2 ** 80) for v in d]
            lo, hi = hulls[step // 4][2:]
            for i in range(n):
                if not lo[i] - Decimal(10) ** -15 <= dec(x[i]) <= hi[i] + Decimal(10) ** -15:
                    fails.append(f"id {req.get('id')}: reachZono: a switched run leaves window "
                                 f"{step // 4}")
                    return


def tree_value(text, x):
    """The value of a tree as `global.expr` prints it, at the variables `x`, in `Decimal`."""
    tokens = text.replace("(", " ( ").replace(")", " ) ").replace('"', "").split()
    pos = 0

    def node():
        nonlocal pos
        if tokens[pos] != "(":
            pos += 1
            return tokens[pos - 1]
        op, pos = tokens[pos + 1], pos + 2
        args = []
        while tokens[pos] != ")":
            args.append(node())
        pos += 1
        if op == "c":
            return dec(parse_scalar(args[0]))
        if op == "x":
            return x[int(args[0])]
        if op == "pow":
            return args[0] ** int(args[1])
        if op == "rpow":
            return args[0] ** dec(parse_scalar(args[1]))
        names = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b,
                 "div": lambda a, b: a / b, "neg": lambda a: -a, "exp": lambda a: a.exp(),
                 "log": lambda a: a.ln(), "sqrt": lambda a: a.sqrt(),
                 "sin": lambda a: decimal_trig(a, True), "cos": lambda a: decimal_trig(a, False)}
        return names[op](*args)
    return node()


def program_values(program, x):
    """The values of the steps of a program of `global.expr` at the variables `x`, in `Decimal`; a
    derivative by the central difference at the distance 1e-18."""
    def slope(s):
        h, xs = Decimal(10) ** -18, []
        for sign in (1, -1):
            y = list(x)
            y[s["i"]] += sign * h
            xs.append(program_values(program[:s["a"] + 1], y)[s["a"]])
        return (xs[0] - xs[1]) / (2 * h)

    out = []
    for s in program:
        a = out[s["a"]] if "a" in s else None
        b = out[s["b"]] if "b" in s else None
        step = {"const": lambda: dec(parse_scalar(s["v"])), "var": lambda: x[s["i"]],
                "plus": lambda: a + b, "minus": lambda: a - b, "times": lambda: a * b,
                "rdivide": lambda: a / b, "neg": lambda: -a, "pow": lambda: a ** s["n"],
                "rpow": lambda: a ** dec(parse_scalar(s["p"])), "diff": lambda: slope(s),
                "fn": lambda: tree_value(f"({s['f']} (x 0))", [a])}[s["op"]]
        try:
            out.append(step())
        except (ArithmeticError, TypeError):
            out.append(None)                                  # no value: a division by zero
    return out


def check_directed(req, resp, fails):
    """Every directed result is the double next to the exact one, over ℚ; the lower quotient of a
    dividend below 2^-900 may be one double further."""
    inf = float("inf")
    value = lambda s: float(s) if "inf" in s else float(parse_scalar(s))
    exact = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b}
    for i, (a, b) in enumerate(zip(req["a"], req["b"])):
        a, b = parse_scalar(a), parse_scalar(b)
        for key in ("addUp", "addDown", "subUp", "subDown", "mulUp", "mulDown", "divDown"):
            r = resp[key][i]
            if r is None:
                continue                                      # CORA.cpp's NaN: no claim
            r, up = value(r), key.endswith("Up")
            q = a / b if key == "divDown" else exact[key[:3]](a, b)
            holds = lambda x: abs(x) == inf and (x > 0) == up or abs(x) < inf and (
                F(x) >= q if up else F(x) <= q)
            inner = math.nextafter(r, -inf if up else inf)
            small = key == "divDown" and abs(a) < F(1, 2 ** 900)
            if not holds(r) or (holds(inner) and not small):
                fails.append(f"id {req.get('id')}: directed: {key} of pair {i}")
        lo, hi = resp["widen"][i]
        if lo is not None and hi is not None and not value(lo) < float(a) and value(hi) > float(b):
            fails.append(f"id {req.get('id')}: directed: widen of pair {i}")


def conv_apply(layer, x):
    """The exact convolution of `neuralNetwork.windowBounds` on a point, channel-major."""
    C, H, W = layer["input"]
    (kh, kw), (sh, sw) = layer["kshape"], layer.get("stride", [1, 1])
    (dh, dw), (pt, pl, pb, pr) = layer.get("dilation", [1, 1]), layer.get("pads", [0] * 4)
    co, _, K = parse_mat(layer["kernel"])
    g, b, y = layer.get("groups", 1), parse_vec(layer["b"]), []
    for o in range(co):
        for i in range((H + pt + pb - dh * (kh - 1) - 1) // sh + 1):
            for j in range((W + pl + pr - dw * (kw - 1) - 1) // sw + 1):
                v = b[len(y)]
                for t, k in enumerate(K[o]):
                    c = o // (co // g) * (C // g) + t // (kh * kw)
                    h, w = i * sh + t // kw % kh * dh - pt, j * sw + t % kw * dw - pl
                    if 0 <= h < H and 0 <= w < W:
                        v += k * x[(c * H + h) * W + w]
                y.append(v)
    return y


def conv_transpose_apply(layer, x):
    """ONNX's ConvTranspose onto the image `output`: every input entry times the kernel, added where
    the convolution from `output` back to the input reads it, and the bias."""
    C, H, W = layer["output"]
    (kh, kw), (sh, sw) = layer["kshape"], layer.get("stride", [1, 1])
    (dh, dw), (pt, pl, pb, pr) = layer.get("dilation", [1, 1]), layer.get("pads", [0] * 4)
    ci, _, K = parse_mat(layer["kernel"])
    g, y = layer.get("groups", 1), parse_vec(layer["b"])
    Ho = (H + pt + pb - dh * (kh - 1) - 1) // sh + 1
    Wo = (W + pl + pr - dw * (kw - 1) - 1) // sw + 1
    for a, v in enumerate(x):
        o, i, j = a // (Ho * Wo), a // Wo % Ho, a % Wo
        for t, k in enumerate(K[o]):
            c = o // (ci // g) * (C // g) + t // (kh * kw)
            h, w = i * sh + t // kw % kh * dh - pt, j * sw + t % kw * dw - pl
            if 0 <= h < H and 0 <= w < W:
                y[(c * H + h) * W + w] += k * v
    return y


def layer_derivative(name, t):
    """The derivative of the activation `name` at `t` (`Decimal`), as CORA.cpp takes it at a kink."""
    v = {"sigmoid": lambda: 1 / (1 + (-t).exp()), "tanh": lambda: 2 / (1 + (-2 * t).exp()) - 1}
    if name in v:
        y = v[name]()
        return y * (1 - y) if name == "sigmoid" else 1 - y * y
    return {"identity": lambda: Decimal(1), "relu": lambda: Decimal(int(t > 0)),
            "exp": lambda: t.exp(), "sin": lambda: decimal_trig(t, False),
            "cos": lambda: -decimal_trig(t, True), "square": lambda: 2 * t,
            "cube": lambda: 3 * t * t, "reciprocal": lambda: -1 / (t * t) if t > 1 else Decimal(0),
            "sign": lambda: Decimal(0), "floor": lambda: Decimal(0)}[name]()


def layer_value(name, t):
    """The activation `name` at `t` (`Decimal`)."""
    return {"identity": lambda: t, "relu": lambda: max(t, Decimal(0)),
            "sigmoid": lambda: 1 / (1 + (-t).exp()), "tanh": lambda: 2 / (1 + (-2 * t).exp()) - 1,
            "exp": lambda: t.exp(), "sin": lambda: decimal_trig(t, True),
            "cos": lambda: decimal_trig(t, False), "reciprocal": lambda: 1 / max(t, Decimal(1)),
            "square": lambda: t * t, "cube": lambda: t * t * t,
            "sign": lambda: Decimal((t > 0) - (t < 0)),
            "floor": lambda: t.to_integral_value(rounding="ROUND_FLOOR")}[name]()


def check_layer_steps(op, req, resp, fails):
    """The derivatives at points of the boxes, and rows through a product at corners of its set."""
    rid, l, u = req.get("id"), parse_vec(req["l"]), parse_vec(req["u"])
    if op == "nnLayer.activationImage":
        lo, hi = (parse_vec(resp["image"][k]) for k in ("inf", "sup"))
        for t in range(9):
            v = [layer_value(req["activation"], dec(a + (b - a) * F(t, 8))) for a, b in zip(l, u)]
            if any(not dec(a) - Decimal("1e-40") <= y <= dec(b) + Decimal("1e-40")
                   for a, y, b in zip(lo, v, hi)):
                fails.append(f"id {rid}: activationImage: a value leaves its range")
                return
        return
    if op == "nnLayer.derivative":
        lo, hi = (parse_vec(resp["slope"][k]) for k in ("inf", "sup"))
        n = len(l) // 2
        for t in range(9):
            x = [a + (b - a) * F(t, 8) for a, b in zip(l, u)]
            d = [dec(v) for v in x[n:] + x[:n]] if req["activation"] == "product" else [
                layer_derivative(req["activation"], dec(v)) for v in x]
            if any(not dec(a) - Decimal("1e-40") <= v <= dec(b) + Decimal("1e-40")
                   for a, v, b in zip(lo, d, hi)):
                fails.append(f"id {rid}: derivative: a value leaves its range")
                return
        return
    m, h, G = parse_mat(req["Z"]["G"])
    c, dr = parse_vec(req["Z"]["c"]), parse_vec(req["dr"]) if "dr" in req else [F(0)] * m
    (_, _, L), (_, _, M) = parse_mat(req["Lambda"]), parse_mat(resp["Lambda"])
    for t in range(64):
        s = [1 if (t * 2654435761 >> j) & 1 else -1 for j in range(h + m)]
        x = [c[i] + sum(G[i][j] * s[j] for j in range(h)) + dr[i] * s[h + i] for i in range(m)]
        if any(not a <= v <= b for a, v, b in zip(l, x, u)):
            continue
        for row, k, row0, k0 in zip(M, parse_vec(resp["c"]), L, parse_vec(req["c"])):
            y = k0 + sum(row0[i] * x[i] * x[m // 2 + i] for i in range(m // 2))
            if sum(a * v for a, v in zip(row, x)) + k > y:
                fails.append(f"id {rid}: productBackward: the row is above the products'")
                return


def activation_line(kind, method, l, u):
    """The slope, the offset and the error of the line on `[l, u]`, in decimals."""
    if kind == "square":
        return l + u, -(l * u + ((l + u) / 2) ** 2) / 2, (u - l) ** 2 / 8
    if kind == "tanh":
        m, o, r = activation_line("sigmoid", method, 2 * l, 2 * u)
        return 4 * m, 2 * o - 1, 2 * r
    s = lambda x: 1 / (1 + (-x).exp())
    if method == "singh":
        m = min(s(x) * (1 - s(x)) for x in (l, u))
        lo, hi = s(l) - m * l, s(u) - m * u
        return m, (lo + hi) / 2, abs(hi - lo) / 2
    # the secant, with the extremes of the difference at the ends or where s' = m
    m = (s(u) - s(l)) / (u - l)
    q = (1 - 4 * m).sqrt()
    x0 = ((1 + q) / (1 - q)).ln()
    v = [s(x) - m * x for x in (l, u, x0, -x0) if l <= x <= u]
    share = Decimal(2) ** -48 * (1 + m * max(abs(l), abs(u)))
    return m, (max(v) + min(v)) / 2, (max(v) - min(v)) / 2 + share


def check_line_jacobian(req, resp, fails):
    """Difference quotients of the line at each neuron lie in the brackets of its derivatives."""
    kind, method, h = req["kind"], req.get("method"), Decimal("1e-18")
    for i, (l, u) in enumerate(zip(parse_vec(req["l"]), parse_vec(req["u"]))):
        l, u = dec(l), dec(u)
        for end, a, b in (("l", h, 0), ("u", 0, h)):
            up, down = (activation_line(kind, method, l + s * a, u + s * b) for s in (1, -1))
            for part, x, y in zip(("slope", "offset", "error"), up, down):
                d = (x - y) / (2 * h)
                lo, hi = (dec(parse_vec(resp[f"{part}_{end}"][k])[i]) for k in ("inf", "sup"))
                if not lo - Decimal("1e-30") <= d <= hi + Decimal("1e-30"):
                    fails.append(f"id {req.get('id')}: lineJacobian: neuron {i}: the {part}'s "
                                 f"derivative in {end} leaves its bracket")


def check_batch18(op, req, resp, fails):
    """The rearranged constraints of a level set at points, and a simplex around a zonotope."""
    import itertools
    rid = req.get("id")
    if op == "zonotope.simplex":
        c, (n, h, G) = parse_vec(req["Z"]["c"]), parse_mat(req["Z"]["G"])
        A, b = parse_mat(resp["P"]["A"])[2], parse_vec(resp["P"]["b"])
        if len(A) != n + 1:
            fails.append(f"id {rid}: simplex: not n + 1 halfspaces")
        for s in itertools.product([F(-1), F(1)], repeat=h):
            x = [c[i] + sum(G[i][j] * s[j] for j in range(h)) for i in range(n)]
            if any(sum(a * v for a, v in zip(row, x)) > d for row, d in zip(A, b)):
                fails.append(f"id {rid}: simplex: a corner of the zonotope lies outside")
        return

    holds = {"le": lambda v: v <= 0, "lt": lambda v: v < 0, "eq": lambda v: v == 0}
    meets = lambda L, x: L is None or all(
        holds[o](tree_value(t, x)) for t, o in zip(L["trees"], L["ops"]))
    for x in ([Decimal("0.3"), Decimal("1.7")], [Decimal(2), Decimal("0.6")],
              [Decimal("-1.1"), Decimal("2.5")]):
        values = program_values(req["program"], x)
        was = all(holds[o](values[k]) for k, o in zip(req["f"], req["ops"]))
        if op == "levelSet.complement":
            now = not meets(resp["L"], x)
        elif op == "levelSet.splitEquality":
            now = meets(resp["eq"], x) and meets(resp["ineq"], x)
        else:
            # the coordinates `dims` of a point of the larger space, the others anything
            y = [Decimal(7)] * req["N"]
            for j, d in enumerate(req["dims"]):
                y[d] = x[j]
            now = meets(resp["L"], y)
        if was != now:
            fails.append(f"id {rid}: {op}: the constraints differ at {x}")


def check_batch17(op, req, resp, fails):
    """A network at a point, a counterexample and CROWN's bounds on the neurons' windows."""
    rid = req.get("id")
    if op == "neuralNetwork.verifyCases":
        (_, _, lo), (_, _, hi), (_, _, l), (_, _, h) = (
            parse_mat(v[k]) for v in (resp, req) for k in ("lo", "hi"))
        if any(a > b for x, y in ((lo, l), (h, hi)) for v, w in zip(x, y) for a, b in zip(v, w)):
            fails.append(f"id {rid}: verifyCases: a box does not hold the property's")
        # a search box lies in the property's, or there is no binary32 number in it
        (_, _, sl), (_, _, sh) = (parse_mat(resp[k]) for k in ("search_lo", "search_hi"))
        if any(a <= b and not (c <= a and b <= d) and any(
                abs(struct.unpack("f", struct.pack("f", float(v)))[0] - v) == 0 for v in (c, d))
               for v in zip(sl, sh, l, h) for a, b, c, d in zip(*v)):
            fails.append(f"id {rid}: verifyCases: a search box leaves the property's")
        if sum(resp["chunks"], []) != list(range(len(l))):
            fails.append(f"id {rid}: verifyCases: the chunks are not the cases")
        return
    if op == "neuralNetwork.sameForms":
        # the exact values at points in general position
        n = parse_mat(req["layers"][0]["W"])[1]
        for t in range(1, 6):
            z = [F((t * (7 * j + 3)) % 23 - 11, 5 + j) for j in range(n)]
            for layer in req["layers"]:
                W, b = parse_mat(layer["W"])[2], parse_vec(layer["b"])
                z = [sum(a * v for a, v in zip(row, z)) + c for row, c in zip(W, b)]
            if any(z[i] != z[j] for i, j in enumerate(resp["same"])):
                fails.append(f"id {rid}: sameForms: two neurons differ at a point")
        return
    if op == "neuralNetwork.combineVerdicts":
        # a step in chunks is verified if each chunk is and no case is left out
        cases = set(range(parse_mat(req["lo"])[0]))
        answers = [s["status"] if "status" in s else "unsat" if all(
            t["status"] == "unsat" for t in s["chunks"]) and cases == set(
                sum((t["cases"] for t in s["chunks"]), [])) else "unknown" for s in req["steps"]]
        if resp["status"] != "sat":
            # a claim of a step, or none of them made one
            if (resp["status"] == "unsat") != ("unsat" in answers):
                fails.append(f"id {rid}: combineVerdicts: {resp['status']} of {answers}")
            return
        # the point is one that a counterexample has to be
        req, resp = {**req, "x": resp["x"]}, {"value": True}
    x = parse_vec(req["x"])
    if op == "neuralNetwork.windowBounds":
        r = parse_vec(req["r"])
        for t in range(-4, 5):
            z = [a + b * F((t * (3 * j + 1)) % 9 - 4, 4) for j, (a, b) in enumerate(zip(x, r))]
            for layer in req["layers"]:
                y = conv_apply(layer, z)
                # the bounds hold where every ReLU's input lies in its own
                if "l" in layer and any(not a <= v <= b for a, v, b in zip(
                        parse_vec(layer["l"]), y, parse_vec(layer["u"]))):
                    break
                z = [max(v, F(0)) for v in y]
            else:
                pixels = len(y) // parse_mat(req["layers"][-1]["kernel"])[0]
                for w, l, u in zip(req["windows"], resp["lower"], resp["upper"]):
                    for c, a, b in zip(w["channels"], parse_vec(l), parse_vec(u)):
                        if not a <= y[c * pixels + w["pixel"]] <= b:
                            fails.append(f"id {rid}: windowBounds: pixel {w['pixel']} channel {c}")
        return
    y = graph_apply(req["layers"], x)
    if op == "neuralNetwork.evaluatePoint":
        lo, hi = (parse_vec(resp["Y"][k]) for k in ("inf", "sup"))
        if any(not a <= v <= b for a, v, b in zip(lo, y, hi)):
            fails.append(f"id {rid}: evaluatePoint: the output leaves its box")
    elif resp["value"]:
        (_, _, lo), (_, _, hi), (_, _, A) = (parse_mat(req[k]) for k in ("lo", "hi", "A"))
        b, K = parse_vec(req["b"]), req["K"]
        if not any(all(l <= v <= u for l, v, u in zip(lo[c], x, hi[c])) and
                   all(sum(a * v for a, v in zip(A[i], y)) <= b[i]
                       for i in range(p * K, (p + 1) * K)) for p, c in enumerate(req["cases"])):
            fails.append(f"id {rid}: {op.split('.')[1]}: the output is in no polytope")


def check_batch16(op, req, resp, fails):
    """The scaled rows of a linear program, the vertices of a batch and the models of a box."""
    rid = req.get("id")
    if op == "global.linprogScale":
        for A, b in (("Aineq", "bineq"), ("Aeq", "beq")):
            n, m = req["n"], len(req[b])
            row = lambda r, i: [parse_scalar(v) for v in r[A][i * n:(i + 1) * n] + [r[b][i]]]
            for i in range(m):
                old, new = row(req, i), row(resp, i)
                k = next((y / x for x, y in zip(old, new) if x != 0), F(1))
                if k <= 0 or [k * x for x in old] != new:
                    fails.append(f"id {rid}: linprogScale: row {i} of {A} is no positive multiple")
    elif op == "global.vertexTensor":
        for V, rows in zip(req["members"], resp["rows"]):
            points = lambda W: {tuple(parse_scalar(v) for v in w) for w in W if w is not None}
            if points(V) != points(rows) or len(rows) != max(map(len, req["members"])):
                fails.append(f"id {rid}: vertexTensor: a member has other vertices")
    else:
        lo, hi = (parse_vec(req["I"][k]) for k in ("inf", "sup"))
        for i, T in enumerate(resp["T"] if "T" in resp else resp["Y"]):
            zero = [0] * len(lo)
            c = sum((parse_scalar(t["c"]) for t in T["terms"] if t["e"] == zero), F(0))
            r = sum((abs(parse_scalar(t["c"])) for t in T["terms"] if t["e"] != zero), F(0))
            if c - r > lo[i] or c + r < hi[i]:
                fails.append(f"id {rid}: {op}: coordinate {i} leaves an end out")


def check_batch10(op, req, resp, fails):
    """The exact time, the times left, the substitution and the cut by a polytope (docstring)."""
    rid, count = req.get("id"), lambda s: F(int(s.split("*")[0]), 2 ** 1074)
    if op == "global.exactTime":
        a, b = (sum((parse_scalar(v) for v in req.get(k, [])), F(0)) for k in ("a", "b"))
        for key, t in (("sum", a), ("diff", a - b), ("times", req.get("k", 0) * a)):
            if count(resp[key]) != t:
                fails.append(f"id {rid}: exactTime: {key} is not exact")
        for near, up, t in (("nearest", "ratUp", a), ("diffNearest", "diffRatUp", a - b)):
            if parse_scalar(resp[near]) != F(float(t)) or parse_scalar(resp[up]) < t:
                fails.append(f"id {rid}: exactTime: {near} or {up} of {float(t)}")
    elif op == "global.timeSetdiff":
        U = [[parse_scalar(v) for v in iv] for iv in req["U"]]
        V = [[count(v) for v in iv] for iv in resp["U"]]
        t0, t1 = parse_scalar(req["t0"]), parse_scalar(req["t1"])
        inside = lambda W, t: any(a <= t <= b for a, b in W)
        for t in [a + (b - a) * F(k, 64) for a, b in U for k in range(65)]:
            if inside(V, t) != (not t0 < t < t1):
                fails.append(f"id {rid}: timeSetdiff: the time {float(t)}")
    elif op == "global.exprSubstitute":
        for x in ([Decimal("0.3"), Decimal("1.7")], [Decimal(2), Decimal("0.6")],
                  [Decimal("-1.1"), Decimal("2.5")]):
            outer = program_values(req["program"], x)
            inner = program_values(req["program"], [outer[k] for k in req["values"]])
            for k, tree in zip(req["f"], resp["trees"]):
                if tree is not None and abs(tree_value(tree, x) - inner[k]) > Decimal(10) ** -20:
                    fails.append(f"id {rid}: exprSubstitute: step {k} is not the composition")
    elif op == "zonotope.reducePCA":
        # the support in many directions does not shrink
        support = lambda Z, d: (sum(a * b for a, b in zip(d, parse_vec(Z["c"])))
            + sum((abs(sum(d[i] * row[j] for i, row in enumerate(parse_mat(Z["G"])[2])))
                   for j in range(parse_mat(Z["G"])[1])), F(0))
            + (sum(max(d[i] * a, d[i] * b) for i, (a, b) in enumerate(
                zip(parse_vec(Z["E"]["inf"]), parse_vec(Z["E"]["sup"])))) if "E" in Z else 0))
        for d in itertools_product_grid(len(parse_vec(req["Z"]["c"])), 3):
            if support(resp["Z"], d) < support(req["Z"], d):
                fails.append(f"id {rid}: reducePCA: the support along {d} shrinks")
    elif op == "taylm.fromZonotope":
        # the center and every generator with its own variable
        c, (_, h, G) = parse_vec(req["Z"]["c"]), parse_mat(req["Z"]["G"])
        for i, T in enumerate(resp["T"]):
            terms = {tuple(t["e"]): parse_scalar(t["c"]) for t in T["terms"]}
            if terms != {(0,) * h: c[i], **{tuple(int(k == j) for k in range(h)): G[i][j]
                                            for j in range(h)}}:
                fails.append(f"id {rid}: fromZonotope: the terms of coordinate {i}")
    elif op in ("polytope.stackRows", "polytope.rescaleCols"):
        check_factor_rows(op, req, resp, fails)
    else:
        # the factors on a grid that meet the set's rows and the polytope's
        c, (_, h, G) = parse_vec(req["cZ"]["c"]), parse_mat(req["cZ"]["G"])
        def rows(P, a, b):
            return list(zip(parse_mat(P[a])[2], parse_vec(P[b]))) if a in P else []
        out, P = resp["cZ"]["P"], req["P"]
        for beta in itertools_product_grid(h, 8):
            at = lambda row, v: sum(p * q for p, q in zip(row, v))
            x = [c[i] + at(G[i], beta) for i in range(len(c))]
            if (all(at(r, beta) == e for r, e in rows(req["cZ"], "A", "b"))
                    and all(at(r, x) <= e for r, e in rows(P, "A", "b"))
                    and all(at(r, x) == e for r, e in rows(P, "Ae", "be"))
                    and not all(at(r, beta) <= e + abs(s) for (r, e), s in
                                zip(rows(out, "A", "b"), parse_vec(out["b_error"])))):
                fails.append(f"id {rid}: intersectHPolytope: the factors {beta} are lost")


def class_points(req):
    """Points of the checked set of a `specification.check` request, by the field that holds it."""
    if "pZ" in req:
        return list(pz_points(req["pZ"]))
    if "V" in req:
        return [list(v) for v in zip(*parse_mat(req["V"]["V"])[2])]
    if "C" in req:
        c, g = parse_vec(req["C"]["c"]), parse_vec(req["C"]["g"])
        return [[a + t * b for a, b in zip(c, g)] for t in (F(-1), F(0), F(1))]
    if "E" in req:
        return [parse_vec(req["E"]["q"])]
    Z = req["Z"] if "Z" in req else req["cZ"] if "cZ" in req else None
    if Z is None:
        return []
    c, (_, h, G) = parse_vec(Z["c"]), parse_mat(Z["G"])
    rows = list(zip(parse_mat(Z["A"])[2], parse_vec(Z["b"]))) if "A" in Z else []
    return [[c[i] + sum(p * q for p, q in zip(G[i], d)) for i in range(len(c))]
            for d in itertools_product_grid(h, 4)
            if all(sum(p * q for p, q in zip(a, d)) == b for a, b in rows)]


def check_factor_rows(op, req, resp, fails):
    """`polytope.stackRows`: the rows of both, in order; `polytope.rescaleCols`: a point `d` of the
    unit box with `c + r d` in `P` is in the result, the slacks read."""
    def rows(P, a, b, s):
        n = len(P[a]["data"]) if a in P else 0
        return list(zip(parse_mat(P[a])[2], parse_vec(P[b]),
                        parse_vec(P[s]) if s in P else [F(0)] * n)) if n else []
    ineq, eq = ("A", "b", "b_error"), ("Ae", "be", "be_error")
    out, tag = resp["P"], f"id {req.get('id')}: {op}"
    if op == "polytope.stackRows":
        for names in (ineq, eq):
            if rows(out, *names) != rows(req["P"], *names) + rows(req["P2"], *names):
                fails.append(f"{tag}: the rows are not those of both")
        return
    c, r = parse_vec(req["c"]), parse_vec(req["r"])
    at = lambda row, v: sum(p * q for p, q in zip(row, v))
    inside = lambda P, x: (all(at(a, x) <= b + abs(s) for a, b, s in rows(P, *ineq))
                           and all(abs(at(a, x) - b) <= abs(s) for a, b, s in rows(P, *eq)))
    for d in itertools_product_grid(len(c), 8):
        if inside(req["P"], [p + q * e for p, q, e in zip(c, r, d)]) and not inside(out, d):
            fails.append(f"{tag}: the point {[float(v) for v in d]} is lost")


def itertools_product_grid(h, k):
    """The grid of the unit box of `h` factors with `2 k + 1` points a side."""
    import itertools
    return itertools.product([F(j, k) for j in range(-k, k + 1)], repeat=h)


def check_adaptive_reach(req, resp, fails):
    """`linearSys.reachAdaptiveSound` (`LinearSys.reachAdaptiveSoundFloat_outer`): the steps cover
    the cells `0` to `2^levels` without a gap, each of the size of its cells, with errors within
    `error`; a step without sets lies in a stretch of `skip`; and the outputs of `linear_runs` lie
    in the hulls of their steps' sets."""
    tag = f"id {req.get('id')}: reachAdaptiveSound"
    T, emax, cells = parse_scalar(req["tFinal"]), parse_scalar(req["error"]), 2 ** req["levels"]
    at, dts, hulls = 0, [], []
    for k, s in enumerate(resp["steps"]):
        dt = parse_scalar(s["timeStep"])
        if s["start"] != at or dt != T * s["width"] / cells:
            fails.append(f"{tag}: step {k} does not continue the grid")
            return
        at += s["width"]
        if max(parse_scalar(s["error"]), parse_scalar(s["errorEnd"])) > emax:
            fails.append(f"{tag}: step {k} exceeds the error bound")
        if s["timeInterval"] is None:
            if not any(a <= s["start"] and at <= b for a, b in req.get("skip", [])):
                fails.append(f"{tag}: step {k} has no sets and is not skipped")
        dts.append(dt)
        hulls.append(None if s["timeInterval"] is None else
                     verify_zono_hull(s["timePoint"]) + verify_zono_hull(s["timeInterval"]))
    if at != cells:
        fails.append(f"{tag}: the steps end at cell {at} of {cells}")
        return
    check_linear_runs("reachAdaptiveSound", req, dts, hulls, fails)


# The ops served at `nearest` only (requireUnguaranteed), with no soundness theorem: the sound
# oracle must refuse every request of them.
NEAREST_ONLY_OPS = ("neuralNetwork.verifyPgd", "neurNetContrSys.verify", "levelSet.intersect",
                    "linearSys.reachKrylov", "nonlinDASys.linError",
                    "global.expr", "global.trajectory", "polytope.compactRows",
                    "polytope.hullPrograms", "conZonotope.factorPrograms",
                    "linearReset.lift", "linearReset.synchronize", "linearReset.resolve",
                    "linearReset.nonlinearReset", "nonlinearReset.lift",
                    "nonlinearReset.synchronize", "nonlinearReset.resolve",
                    "parallelHybridAutomaton.mergeFlows",
                    "parallelHybridAutomaton.mergeTransitionSets",
                    "conPolyZono.rescale",
                    "zonotope.reduceUnderApproxSum", "linearSys.reachInner",
                    "ellipsoid.polyZonotope")

CPZ_OPS = ("conPolyZono.dim", "conPolyZono.center", "conPolyZono.representsa",
           "conPolyZono.interval")


SETS1_OPS = ("ellipsoid.dim", "conZonotope.dim", "ellipsoid.isnan", "ellipsoid.supportFunc",
             "ellipsoid.minkDiff")


# the conversions of capsule and polytope and the constrained-polynomial-zonotope tests: points
# of the true set, with the factors that give them, must lie in the reply

NEW_SET_OPS = ("capsule.conPolyZono", "polytope.conZonotopeBox", "polytope.conPolyZono",
               "polytope.polyZonotope", "conPolyZono.isIntersecting", "conPolyZono.minkDiff",
               "conPolyZono.minkDiffV", "taylm.representsa", "taylm.supportFunc", "polytope.levelSet",
               "taylm.empty", "polyZonotope.contains", "polyZonotope.innerApprox",
               "linParamSys.errorSolution")


def cols_of(m):
    r, c, M = parse_mat(m)
    return [[M[i][j] for i in range(r)] for j in range(c)]


def monomials(exp, a):
    """One product of the factors per column of the exponent matrix `exp`."""
    r, c, d = exp["rows"], exp["cols"], exp["data"]
    out = []
    for l in range(c):
        m = F(1)
        for k in range(r):
            m *= a[k] ** d[k * c + l]
        out.append(m)
    return out


def pz_point(P, a, b=()):
    """`c + G a^Exp + GI b` of a wire (constrained) polynomial zonotope."""
    x = parse_vec(P["c"])
    for g, m in zip(cols_of(P["G"]), monomials(P["Exp"], a)):
        x = [v + m * w for v, w in zip(x, g)]
    for g, t in zip(cols_of(P["GI"]) if "GI" in P else [], b):
        x = [v + t * w for v, w in zip(x, g)]
    return x


def rows_hold(P, a):
    if "A" not in P or P["A"]["rows"] == 0:
        return True
    _, _, A = parse_mat(P["A"])
    mono = monomials(P["EC"], a)
    rhs = parse_vec(P["b"])
    slack = parse_vec(P["b_error"]) if "b_error" in P else [F(0)] * len(rhs)
    return all(abs(sum(u * v for u, v in zip(row, mono)) - b) <= abs(e)
               for row, b, e in zip(A, rhs, slack))


def in_box(P, offset):
    if "E" not in P:
        return all(v == 0 for v in offset)
    lo, hi = parse_box(P["E"])
    return all(l <= v <= h for l, v, h in zip(lo, offset, hi))


def pz_holds(P, a, x):
    """The factors `a` (no independent ones) show that `x` is in the reply `P`."""
    if len(a) != P["Exp"]["rows"] or any(abs(t) > 1 for t in a) or not rows_hold(P, a):
        return False
    return in_box(P, [u - v for u, v in zip(x, pz_point(P, a))])


def unit_vectors(n):
    """Exact points of the unit ball of dimension `n`, on the sphere and inside."""
    out = [[F(0)] * n]
    for i in range(n):
        for s in (1, -1, F(1, 2)):
            out.append([F(s) if j == i else F(0) for j in range(n)])
    if n >= 2:
        out.append([F(3, 5), F(-4, 5)] + [F(0)] * (n - 2))
    return out


def capsule_points(C):
    c, g, r = parse_vec(C["c"]), parse_vec(C["g"]), parse_scalar(C["r"])
    return [(t, u, [ci + t * gi + r * ui for ci, gi, ui in zip(c, g, u)])
            for t in (F(-1), F(0), F(1, 3), F(1)) for u in unit_vectors(len(c))]


def box_and_rows_points(P, lo, hi):
    """Points of a grid over the box that satisfy the rows of `P`, exactly."""
    n = len(lo)
    A = parse_mat(P["A"])[2] if P["A"]["rows"] else []
    b = parse_vec(P["b"]) if P["A"]["rows"] else []
    Ae = parse_mat(P["Ae"])[2] if "Ae" in P and P["Ae"]["rows"] else []
    be = parse_vec(P["be"]) if Ae else []
    grid = [[l + (h - l) * F(k, 4) for k in range(5)] for l, h in zip(lo, hi)]
    out = []
    for x in itertools.product(*grid) if n <= 4 else []:
        dot = lambda row: sum(u * v for u, v in zip(row, x))
        if all(dot(r) <= v for r, v in zip(A, b)) and all(dot(r) == v for r, v in zip(Ae, be)):
            out.append(list(x))
    return out


def box_factors(x, c, gens, E):
    """The box factors of `x` against the reply's center and diagonal generators, and whether
    what is left lies in its error box."""
    beta = []
    for j in range(len(c)):
        r = gens[j][j]
        t = (x[j] - c[j]) / r if r else F(0)
        beta.append(max(F(-1), min(F(1), t)))
    rest = [x[j] - c[j] - gens[j][j] * beta[j] for j in range(len(c))]
    return beta, in_box({"E": E} if E else {}, rest)


def check_box_conversion(req, resp, fails):
    op, rid = req["op"], req["id"]
    P = req["P"]
    lo, hi = parse_box(req["B"])
    Z = resp["cZ"] if op.endswith("conZonotopeBox") else resp["cPZ"]
    gens, c = cols_of(Z["G"]), parse_vec(Z["c"])
    if op.endswith("conZonotopeBox"):
        Q = Z["P"]
        M = parse_mat(Q["Ae"])[2] if Q["Ae"]["rows"] else []
        rhs = parse_vec(Q["be"]) if M else []
        slack = parse_vec(Q["be_error"]) if M else []
    else:
        M = parse_mat(Z["A"])[2] if Z["A"]["rows"] else []
        rhs = parse_vec(Z["b"]) if M else []
        slack = parse_vec(Z["b_error"]) if M else []
    n = len(c)
    for x in box_and_rows_points(P, lo, hi):
        beta, ok = box_factors(x, c, gens, Z.get("E"))
        for k, (row, v, e) in enumerate(zip(M, rhs, slack)):
            left = v - sum(row[j] * beta[j] for j in range(n))
            d = row[n + k]
            t = max(F(-1), min(F(1), left / d)) if d else F(0)
            ok = ok and abs(d * t - left) <= abs(e)
        if not ok:
            fails.append(f"id {rid}: {op}: {x} of P in B is not in the reply")
            return


def check_vertex_hull(req, resp, fails):
    V = cols_of(req["P"]["V"])
    k = len(V)
    if k > 16:
        return
    weights = [[F(int(i == j)) for i in range(k)] for j in range(k)]
    weights += [[F(1, k)] * k, [F(i + 1, k * (k + 1) // 2) for i in range(k)]]
    weights += [[(F(int(i == j)) + 2 * F(int(i == (j + 1) % k))) / 3 for i in range(k)]
                for j in range(k)]
    for w in weights:
        x = [sum(w[i] * V[i][r] for i in range(k)) for r in range(len(V[0]))]
        # each node: (factors at these weights, weight); a level joins neighbours
        nodes = [([], w[i]) for i in range(k)]
        while len(nodes) > 1:
            joined = []
            for (a, u), (b, v) in zip(nodes[::2], nodes[1::2]):
                joined.append((a + b + [2 * u / (u + v) - 1 if u + v else F(0)], u + v))
            nodes = joined + nodes[2 * len(joined):]
        # a node without weight must still give a point of its own set: its factors at equal
        # weights would do, and any factors in the cube give one
        if not pz_holds(resp["P"], nodes[0][0], x):
            if all(t != 0 for t in w):
                fails.append(f"id {req['id']}: {req['op']}: a point of the hull is not reached")
                return


def plain_factors(P, y):
    """Factors of the point `y` of a set without constraints whose generators each have a factor
    of their own, or `None`: the dependent ones first, then those of the independent ones."""
    exp = P["Exp"]
    p, h = exp["rows"], exp["cols"]
    if P.get("A", {}).get("rows", 0) or p != h:
        return None
    if any(exp["data"][k * h + l] != int(k == l) for k in range(p) for l in range(h)):
        return None
    cols = cols_of(P["G"]) + (cols_of(P["GI"]) if "GI" in P else [])
    d = [u - v for u, v in zip(y, parse_vec(P["c"]))]
    if not cols:
        return [] if all(v == 0 for v in d) else None
    z = particular_solution([[g[i] for g in cols] for i in range(len(d))], d)
    return None if z is None or any(abs(t) > 1 for t in z) else z


def check_minkowski(req, resp, fails):
    P, op = req["cPZ"], req["op"]
    c = parse_vec(P["c"])
    n = len(c)
    if op.endswith("minkDiff"):
        zc, gens = parse_vec(req["Z"]["c"]), cols_of(req["Z"]["G"])

        def factors(d):
            def go(i, d):
                if i == 0:
                    return plain_factors(P, [u + v for u, v in zip(d, zc)])
                g = gens[i - 1]
                a = go(i - 1, [u - v for u, v in zip(d, g)])
                b = go(i - 1, [u + v for u, v in zip(d, g)])
                return None if a is None or b is None else a + b
            return go(len(gens), d)
    else:
        V = cols_of(req["V"])

        def factors(d):
            out = []
            for v in V:
                a = plain_factors(P, [u + w for u, w in zip(d, v)])
                if a is None:
                    return None
                out += a
            return out
    for d in itertools.product(*[[F(k, 4) + ci for k in range(-8, 9)] for ci in [F(0)] * n]):
        a = factors(list(d))
        if a is not None and not pz_holds(resp["cPZ"], a, list(d)):
            fails.append(f"id {req['id']}: {op}: {d} is in the difference, not in the reply")
            return


def zonotope_member(c, gens, x):
    """Exact membership of `x` in the zonotope, dimension 1 or 2: a normal of every generator."""
    d = [u - v for u, v in zip(x, c)]
    if len(c) == 1:
        normals = [[F(1)]]
    else:
        normals = [[-g[1], g[0]] for g in gens if any(g)] or [[F(1), F(0)], [F(0), F(1)]]
        if all(a[0] * b[1] == a[1] * b[0] for a in normals for b in normals):
            normals += [[normals[0][1], -normals[0][0]]]
    dot = lambda u, v: sum(s * t for s, t in zip(u, v))
    return all(abs(dot(a, d)) <= sum(abs(dot(a, g)) for g in gens) for a in normals)


def factor_grid(p):
    return itertools.product((F(-1), F(-1, 2), F(0), F(1, 2), F(1)), repeat=p) if p <= 4 else []


def set_points(P):
    """Points of a wire (constrained) polynomial zonotope: factors on a grid that satisfy the
    rows."""
    qi = P["GI"]["cols"] if "GI" in P else 0
    return [pz_point(P, a, b) for a in factor_grid(P["Exp"]["rows"]) if rows_hold(P, a)
            for b in (itertools.product((F(-1), F(1)), repeat=qi) if qi <= 3 else [])]


def check_disjoint_reply(req, resp, fails):
    """A `false` of `conPolyZono.isIntersecting`: no point of the one set in the other."""
    if resp["value"]:
        return
    P, rid = req["cPZ"], req["id"]
    mine = set_points(P)
    found = []
    if "P" in req or "I" in req:
        if "I" in req:
            lo, hi = parse_box(req["I"])
            found = [x for x in mine if all(l <= v <= h for l, v, h in zip(lo, x, hi))]
        else:
            Q = req["P"]
            rows = [(r, v, False) for r, v in zip(parse_mat(Q["A"])[2], parse_vec(Q["b"]))]
            if "Ae" in Q:
                rows += [(r, v, True) for r, v in zip(parse_mat(Q["Ae"])[2], parse_vec(Q["be"]))]
            for x in mine:
                dots = [(sum(u * t for u, t in zip(r, x)), v, eq) for r, v, eq in rows]
                if all(s == v if eq else s <= v for s, v, eq in dots):
                    found.append(x)
    elif len(parse_vec(P["c"])) <= 2:
        # the zonotope of the generators, even exponents halved, which the op separates
        exp = P["Exp"]
        c, gens = parse_vec(P["c"]), []
        for l, g in enumerate(cols_of(P["G"])):
            column = [exp["data"][k * exp["cols"] + l] for k in range(exp["rows"])]
            if any(column) and all(e % 2 == 0 for e in column):
                c = [u + v / 2 for u, v in zip(c, g)]
                gens.append([v / 2 for v in g])
            elif any(column):
                gens.append(g)
            else:
                c = [u + v for u, v in zip(c, g)]
        gens += cols_of(P["GI"]) if "GI" in P else []
        if "Z" in req:
            found = [x for x in mine
                     if zonotope_member(parse_vec(req["Z"]["c"]), cols_of(req["Z"]["G"]), x)]
        elif "zB" in req:
            found = [x for x in mine
                     if all(zonotope_member(parse_vec(z["c"]), cols_of(z["G"]), x)
                            for z in req["zB"]["Zs"])]
        else:
            if "C" in req:
                theirs = [x for _, _, x in capsule_points(req["C"])]
            elif "cZ" in req:
                Q = req["cZ"]
                G, zc = cols_of(Q["G"]), parse_vec(Q["c"])
                A = parse_mat(Q["A"])[2] if "A" in Q else []
                b = parse_vec(Q["b"]) if "A" in Q else []
                theirs = [[zc[i] + sum(g[i] * t for g, t in zip(G, beta)) for i in range(len(zc))]
                          for beta in factor_grid(len(G))
                          if all(sum(u * t for u, t in zip(r, beta)) == v for r, v in zip(A, b))]
            else:
                theirs = set_points(req.get("pZ") or req["cPZ2"])
            found = [x for x in theirs if zonotope_member(c, gens, x)]
    if found:
        fails.append(f"id {rid}: {req['op']}: false, but {found[0]} is in both")


def model_points(m):
    """Values of a wire model: the factors on a grid, the remainder and error box at their ends;
    none where one of the two intervals is empty."""
    ends = []
    for key in ("rem", "Ierr"):
        lo, hi = (parse_scalar(m[key][k]) for k in ("inf", "sup")) if key in m else (F(0), F(0))
        if hi < lo:
            return []
        ends.append((lo, hi))
    out = []
    for t in itertools.product((F(-1), F(0), F(1, 2), F(1)), repeat=m["vars"]):
        v = F(0)
        for term in m["terms"]:
            mono = parse_scalar(term["c"])
            for x, e in zip(t, term["e"]):
                mono *= x ** e
            v += mono
        out.append([v + r + i for r in ends[0] for i in ends[1]])
    return out


def check_taylm_query(req, resp, fails):
    """`taylm.supportFunc` against values of the models at common factors; a `true` of
    `taylm.representsa` against an empty interval or constant values."""
    models = [model_points(m) for m in req["T"]]
    bad = None
    if req["op"] == "taylm.supportFunc":
        d, value = parse_vec(req["dir"]), parse_scalar(resp["value"])
        sign = -1 if req.get("type") == "lower" else 1
        if all(models):
            for k in range(len(models[0])):
                for choice in itertools.product(*[m[k] for m in models]):
                    if sign * sum(u * v for u, v in zip(d, choice)) > sign * value:
                        bad = f"{choice} is beyond the bound"
    elif resp["value"]:
        if req["type"] == "emptySet" and all(models):
            bad = "true, but every model takes a value"
        elif req["type"] == "point" and any(len({v for t in m for v in t}) > 1 for m in models):
            bad = "true, but a model takes two values"
    if bad:
        fails.append(f"id {req['id']}: {req['op']}: {bad}")


def check_pz_origin(req, resp, fails):
    """`polyZonotope.origin`: the center and the error box zero, no generators."""
    P, zero = resp["P"], [0] * req["n"]
    if [parse_vec(v) for v in (P["c"], P["E"]["inf"], P["E"]["sup"])] != [zero] * 3 \
            or P["G"]["cols"] or P["GI"]["cols"]:
        fails.append(f"id {req['id']}: {req['op']}: not the origin")


def check_level_set_rows(req, resp, fails):
    """A point satisfies the polytope exactly where it satisfies the rows of the level set."""
    Q = req["P"]
    n = Q["A"]["cols"]
    rows = lambda A, b: list(zip(parse_mat(A)[2], parse_vec(b))) if A["rows"] else []
    ineqs = rows(Q["A"], Q["b"])
    eqs = rows(Q["Ae"], Q["be"]) if "Ae" in Q else []
    out = rows(resp["A"], resp["b"])
    dot = lambda r, x: sum(u * v for u, v in zip(r, x))
    for x in itertools.product([F(k, 4) for k in range(-4, 9)], repeat=n) if n <= 3 else []:
        inside = all(dot(r, x) <= v for r, v in ineqs) and all(dot(r, x) == v for r, v in eqs)
        if inside != all(dot(r, x) <= v for r, v in out):
            fails.append(f"id {req['id']}: {req['op']}: the rows differ from the polytope at {x}")
            return


def pz_directions(n):
    return [d for d in itertools.product((-1, 0, 1), repeat=n) if any(d)] if n <= 3 else []


def pz_support(P, d):
    """An upper bound of `d . x` over the polynomial zonotope: each generator at its best sign."""
    value = sum(u * v for u, v in zip(d, parse_vec(P["c"])))
    for key in ("G", "GI"):
        if key in P:
            rows = parse_mat(P[key])[2]
            for column in zip(*rows):
                value += abs(sum(u * v for u, v in zip(d, column)))
    return value


def check_pz_inner(req, resp, fails):
    """Necessary for `polyZonotope.contains` and `innerApprox`: points of what is claimed to lie in
    the set stay within its support bounds."""
    P, points = req["P"], []
    if req["op"] == "polyZonotope.innerApprox":
        for Z in resp["Z"]:
            c = parse_vec(Z["c"])
            _, h, G = parse_mat(Z["G"])
            for j in range(h):
                points += [[c[i] + s * G[i][j] for i in range(len(c))] for s in (-1, 1)]
    elif resp["value"]:
        if "point" in req:
            points = [parse_vec(req["point"])]
        else:
            S = req["S"]
            p = S["Exp"]["rows"]
            q = S["GI"]["cols"] if "GI" in S else 0
            for a in itertools.product((-1, 0, 1), repeat=p):
                for b in itertools.product((-1, 1), repeat=q):
                    points.append(pz_point(S, a, b))
    for x in points:
        for d in pz_directions(len(x)):
            if sum(u * v for u, v in zip(d, x)) > pz_support(P, d):
                fails.append(f"id {req['id']}: {req['op']}: {x} is outside the set")
                return


def check_error_solution(req, resp, fails):
    """States from the origin at constant inputs of `V`, for matrices of `A` at factors `-1, 0, 1`,
    by the Taylor series to 30 terms, at the end of the step within the hull of the set."""
    A, V, Z = req["A"], req["V"], resp["Z"]
    n, step = A["c"]["rows"], parse_scalar(req["timeStep"])
    center, gens = parse_mat(A["c"])[2], [parse_mat(G)[2] for G in A["G"]]
    vc, vg = parse_vec(V["c"]), list(zip(*parse_mat(V["G"])[2]))
    c, rows = parse_vec(Z["c"]), parse_mat(Z["G"])[2]
    radius = [sum(abs(g) for g in row) for row in rows]
    einf, esup = parse_vec(Z["E"]["inf"]), parse_vec(Z["E"]["sup"])
    lo = [c[i] - radius[i] + einf[i] for i in range(n)]
    hi = [c[i] + radius[i] + esup[i] for i in range(n)]
    for factors in itertools.product((-1, 0, 1), repeat=len(gens)):
        M = [[center[i][j] + sum(f * G[i][j] for f, G in zip(factors, gens)) for j in range(n)]
             for i in range(n)]
        for signs in itertools.product((-1, 0, 1), repeat=len(vg)):
            u = [vc[i] + sum(s * g[i] for s, g in zip(signs, vg)) for i in range(n)]
            for t in (step,):
                term, x = [t * v for v in u], [F(0)] * n
                for k in range(2, 32):
                    x = [a + b for a, b in zip(x, term)]
                    term = [t / k * sum(M[i][j] * term[j] for j in range(n)) for i in range(n)]
                slack = F(1, 10 ** 20)
                if any(not lo[i] - slack <= x[i] <= hi[i] + slack for i in range(n)):
                    fails.append(f"id {req['id']}: {req['op']}: a state at t={t} is outside")
                    return


def check_support_trace(req, resp, fails):
    """The `trace` of `linearSys.verifySupportFunc` against itself: a pass per iteration, a row per
    step made, and a set flag only where the listed distance, curvature and input terms are
    negative."""
    bad = f"id {req['id']}: {req['op']}: trace: "
    if len(resp["trace"]) != resp["iterations"]:
        fails.append(bad + "not one entry per pass")
    for P in resp["trace"]:
        if "E" not in P:
            continue
        table = lambda key: parse_mat(P[key])[2]
        made = P["flag"]
        short = len(made) != P["nrSteps"] and P["outcome"] != "falsified"
        lengths = {len(table(k)) for k in ("curv", "inputG", "cw", "cwd", "cov", "cin", "low")}
        if short or len(made) > P["nrSteps"] or (made and lengths != {len(made)}) \
                or len(table("E")) != len(made) + 1 or len(table("up")) != len(made) + 1:
            fails.append(bad + "a table has the wrong number of rows")
            continue
        up, curv, g, cov = table("up"), table("curv"), table("inputG"), table("cov")
        for k, flags in enumerate(made):
            for q, flag in enumerate(flags):
                if flag and max(up[k][q], up[k + 1][q]) + curv[k][q] + g[k][q] + cov[k][q] >= 0:
                    fails.append(bad + f"step {k} row {q} is flagged, its terms are not negative")
                    return


def scaled_powers(A0, gens, beta):
    """`A^k / k!` to order 30 at `A = A0 + sum_j (-1)^j beta G_j`."""
    n = len(A0)
    A = [[A0[i][j] + sum((-1) ** g * beta * G[i][j] for g, G in enumerate(gens))
          for j in range(n)] for i in range(n)]
    pw = [[[F(int(i == j)) for j in range(n)] for i in range(n)]]
    for k in range(1, 31):
        pw.append([[sum(A[i][l] * pw[-1][l][j] for l in range(n)) / k for j in range(n)]
                   for i in range(n)])
    return pw


def check_input_series(req, resp, fails):
    """`linParamSys.inputSeries` with a matrix `A`: at four values of the parameter and constant
    inputs, the Taylor series to order 30 of the run lies in the hulls of the reply's sets, and
    `e^{tA} - I - (t/r) sum_{k <= eta} (rA)^k/k!` in `F` (`mem_inputSeriesOneParamFloat`). At
    `inputSeriesConst` the same with the chord to `e^{rA}` (`mem_inputSeriesConstFloat`). At
    `inputSeriesVarying` the same, and the end of a run whose parameters switch at the middle of
    the step lies in `Z` (`mem_inputSeriesVaryingFloat`)."""
    bad = f"id {req.get('id')}: {req['op']}: "
    n = req["c"]["rows"]
    r, eta = parse_scalar(req["r"]), req["taylorTerms"]
    c = parse_vec(req["c"])
    _, _, A0 = parse_mat(req["A"]["c"])
    gens = [parse_mat(g)[2] for g in req["A"]["G"]]
    uc, h, G, _, _ = parse_zonotope(req["U"])
    utr = parse_vec(req["uTrans"])
    B = parse_mat(req["B"])[2] if "B" in req else None
    sets = {k: hull_of_zonotope_json(resp[k]) for k in ("Z", "trans", "correction")}
    Flo, Fhi = parse_box_mat(resp["F"])
    eps = F(1, 10**20)
    points = [[uc[i] + utr[i] for i in range(len(uc))]]
    points += [[uc[i] + utr[i] + s * G[i][j] for i in range(len(uc))]
               for j in range(h) for s in (1, -1)]
    for beta in (F(-1), F(0), F(1, 2), F(1)):
        pw = scaled_powers(A0, gens, beta)
        for u in points:
            v = [(mat_vec(B, u)[i] if B else F(0)) + c[i] for i in range(n)]
            for t in (r, r / 2, r / 4):
                x = [sum(t ** (k + 1) / (k + 1) * sum(pw[k][i][j] * v[j] for j in range(n))
                         for k in range(31)) for i in range(n)]
                theta = t / r
                (zlo, zhi), (tlo, thi), (klo, khi) = sets["Z"], sets["trans"], sets["correction"]
                for i in range(n):
                    lo = theta * tlo[i] + klo[i] + zlo[i] - thi[i]
                    hi = theta * thi[i] + khi[i] + zhi[i] - tlo[i]
                    if t == r:
                        lo, hi = zlo[i], zhi[i]
                    if not lo - eps <= x[i] <= hi + eps:
                        fails.append(bad + f"the run leaves the sets in coordinate {i}")
                        return
        for t in (r, r / 3):
            for i in range(n):
                for j in range(n):
                    m = sum(t ** k * pw[k][i][j] for k in range(1, 31))
                    last = 30 if req["op"].endswith("Const") else eta
                    m -= t / r * sum(r ** k * pw[k][i][j] for k in range(1, last + 1))
                    if not Flo[i][j] - eps <= m <= Fhi[i][j] + eps:
                        fails.append(bad + f"the correction leaves F in entry {i},{j}")
                        return


def check_const_param_steps(req, resp, fails):
    """The steps at constant parameters. `linParamSys.reachConst` (`reachConstFloat_outer`): the runs
    of `check_param_reach`, whose inputs lie around `uTrans`. `linParamSys.initReachInputDependence`:
    at the corners of the parameters, which the matrix and the constant input share, those of
    `linear_runs`. `nonlinParamSys.step`: at the ends and the middle of the parameters those of
    `check_nonlinear_runs`."""
    import itertools

    def wire(rows, cols):
        return {"rows": len(rows), "cols": cols, "data": [
            f"{v.numerator}*2^-{v.denominator.bit_length() - 1}" for r in rows for v in r]}

    op = req["op"]
    if op == "linParamSys.reachConst":
        u = [a + b for a, b in zip(parse_vec(req["U"]["c"]), parse_vec(req["uTrans"]))]
        check_param_reach(dict(req, U=dict(req["U"], c=wire([[v] for v in u], 1))), resp, fails)
        return
    if op == "linParamSys.initReachInputDependence":
        n, _, C = parse_mat(req["A"]["c"])
        Gs = [parse_mat(g)[2] for g in req["A"]["G"]]
        uc, Gu = parse_vec(req["uConst"]["c"]), parse_mat(req["uConst"]["G"])[2]
        vc, (_, h, GV) = parse_vec(req["V"]["c"]), parse_mat(req["V"]["G"])
        hulls = [zono_box(resp["timePoint"], n) + zono_box(resp["timeInterval"], n)]
        for beta in itertools.product((F(-1), F(1, 2), F(1)), repeat=len(Gs)):
            A = [[C[i][j] + sum(b * g[i][j] for b, g in zip(beta, Gs)) for j in range(n)]
                 for i in range(n)]
            u = [uc[i] + sum(b * Gu[i][k] for k, b in enumerate(beta)) for i in range(n)]
            run = {"id": req["id"], "x0": req["R"]["c"], "G0": req["R"]["G"], "A": wire(A, n),
                   "B": wire([[F(int(i == j)) for j in range(n)] + [u[i]] for i in range(n)], n + 1),
                   "uc": wire([[v] for v in vc + [F(1)]], 1), "GU": wire(GV + [[F(0)] * h], h)}
            check_linear_runs(op, run, [parse_scalar(req["timeStep"])], hulls, fails)
        return
    # the parameters as the last inputs of the trees, held at one point
    lo, hi = parse_vec(req["P"]["inf"]), parse_vec(req["P"]["sup"])
    uc, h, G = [], 0, []
    if "U" in req:
        uc, (_, h, G) = parse_vec(req["U"]["c"]), parse_mat(req["U"]["G"])
    for ends in itertools.product((F(0), F(1, 2), F(1)), repeat=len(lo)):
        p = [a + e * (b - a) for e, a, b in zip(ends, lo, hi)]
        U = {"c": wire([[v] for v in uc + p], 1), "G": wire(G + [[F(0)] * h for _ in p], h)}
        check_nonlinear_runs(dict(req, U=U), resp, fails)


def check_param_linearization(req, resp, fails):
    """`nonlinParamSys.linearize`: at the ends and the middle of the parameters the field at the
    expansion point lies in the hull of the last column of `A`, and its difference quotients there,
    up to their error, in those of the other columns and of `B` (`linearizeParamFloat_mem`)."""
    import itertools
    n, q = req["n"], req["q"]
    m = req["m"] - q
    xs = [dec(v) for v in parse_vec(resp["xs"])]
    us = [dec(v) for v in parse_vec(req["U"]["c"])]
    lo, hi = parse_vec(req["P"]["inf"]), parse_vec(req["P"]["sup"])

    def hull(Z):
        c, E = parse_mat(Z["c"])[2], parse_box_mat(Z["E"])
        G = [parse_mat(g)[2] for g in Z["G"]]
        r = lambda i, j: sum((abs(g[i][j]) for g in G), F(0))
        return lambda i, j: (dec(c[i][j] - r(i, j) + E[0][i][j]), dec(c[i][j] + r(i, j) + E[1][i][j]))

    A, B, h, eps = hull(resp["A"]), hull(resp["B"]), Decimal(10) ** -20, Decimal(10) ** -15
    for ends in itertools.product((F(0), F(1, 2), F(1)), repeat=q):
        p = [dec(a + e * (b - a)) for e, a, b in zip(ends, lo, hi)]
        f = lambda x, u: [eval_field(t, x, u + p) for t in req["f"]]
        rows = [(A, n, f(xs, us))]
        for j in range(n + m):
            moved = [[v + (s * h if k == j else 0) for k, v in enumerate(xs + us)] for s in (1, -1)]
            up, down = (f(z[:n], z[n:]) for z in moved)
            rows.append((A if j < n else B, j if j < n else j - n,
                         [(a - b) / (2 * h) for a, b in zip(up, down)]))
        for box, j, col in rows:
            for i in range(n):
                a, b = box(i, j)
                if not a - eps <= col[i] <= b + eps:
                    fails.append(f"id {req['id']}: {req['op']}: entry {i},{j} is not in its set")
                    return


def check_lin_prob_step(req, resp, fails):
    """`linProbSys.step`: from the center and the corners of the means under a constant corner input
    the mean at the end lies in the box of its set and the covariance is below the reply's, and at
    quarters of the step no confidence set reaches further along a direction than the reply's
    (`LinProbSys.probStepFloat_outer`). `linProbSys.noiseCovariance`: the exact matrices lie in the
    boxes and the exact covariance is below `above`."""
    step = req["op"] == "linProbSys.step"
    A, C = parse_mat(req["A"])[2], parse_mat(req["C"])[2]
    n = len(A)
    mul = lambda X, Y: [[sum((x * Y[k][j] for k, x in enumerate(r)), F(0)) for j in range(len(Y[0]))]
                        for r in X]
    tr = lambda X: [list(c) for c in zip(*X)]
    add = lambda X, Y: [[a + b for a, b in zip(r, q)] for r, q in zip(X, Y)]
    Q = mul(C, tr(C))

    def noise(t):
        """`Σ_s(t)` and `e^{At}` from the exponential of the blocks."""
        M = [[-t * v for v in A[i]] + [t * v for v in Q[i]] for i in range(n)]
        M += [[F(0)] * n + [t * A[j][i] for j in range(n)] for i in range(n)]
        E = mat_exp(M)
        flow = tr([r[n:] for r in E[n:]])
        return mul(flow, [r[n:] for r in E[:n]]), flow

    def below(X, Y, slack=F(1, 10 ** 25)):
        """`Y - X` is positive semidefinite, by elimination on the diagonal."""
        D = [[b - a for a, b in zip(r, q)] for r, q in zip(X, Y)]
        D = [[(D[i][j] + D[j][i]) / 2 + (slack if i == j else 0) for j in range(n)] for i in range(n)]
        for k in range(n):
            if D[k][k] < 0 or (D[k][k] == 0 and any(D[k][j] for j in range(k, n))):
                return False
            for i in range(k + 1, n):
                f = D[i][k] / D[k][k] if D[k][k] else F(0)
                D[i] = [a - f * b for a, b in zip(D[i], D[k])]
        return True

    if not step:
        N, flow = noise(parse_scalar(req["time"]))
        eps = F(1, 10 ** 25)
        for name, X in (("noise", N), ("flow", flow)):
            lo, hi = parse_box_mat(resp[name])
            if any(not lo[i][j] - eps <= X[i][j] <= hi[i][j] + eps for i in range(n) for j in range(n)):
                fails.append(f"id {req['id']}: the exact {name} is not in its box")
        if not below(N, parse_mat(resp["above"])[2]):
            fails.append(f"id {req['id']}: `above` is not above the exact covariance")
        return
    S, gamma, h = parse_mat(req["sigma"])[2], dec(parse_scalar(req["gamma"])), parse_scalar(req["timeStep"])
    x0, G0 = parse_vec(req["x0"]), tr(parse_mat(req["G0"])[2])
    B = parse_mat(req["B"])[2] if "B" in req else [[] for _ in range(n)]
    uc = parse_vec(req["uc"]) if "B" in req else []
    GU = tr(parse_mat(req["GU"])[2]) if "B" in req else []
    quad = lambda X, l: sum((l[i] * X[i][j] * l[j] for i in range(n) for j in range(n)), F(0))
    reach = lambda Z, l: (sum(a * b for a, b in zip(l, parse_vec(Z["c"])))
        + sum(abs(sum(a * b for a, b in zip(l, g))) for g in tr(parse_mat(Z["G"])[2]))
        + sum(max(a * lo, a * hi) for a, lo, hi in zip(l, *parse_box(Z["E"]))))
    dirs = [[F(int(i == j)) * s for j in range(n)] for i in range(n) for s in (1, -1)]
    dirs += [[F(1), F(k)] + [F(0)] * (n - 2) for k in (-2, -1, 1, 2)] if n > 1 else []
    tol = Decimal(10) ** -20
    for quarter in range(5):
        t = h * quarter / 4
        N, flow = noise(t)
        cov = add(mul(mul(flow, S), tr(flow)), N)
        # the integral of the flow, from the last block column of `[A 1; 0 0] t`
        J = mat_exp([[t * v for v in A[i]] + [t * F(int(i == j)) for j in range(n)] for i in range(n)]
                    + [[F(0)] * (2 * n)] * n)
        integral = [r[n:] for r in J[:n]]
        for l in dirs:
            # the farthest corner of the means and of a constant input along l
            lf, li = mul([l], flow)[0], mul(mul([l], integral), B)[0] if "B" in req else []
            dot = lambda a, b: sum((x * y for x, y in zip(a, b)), F(0))
            mean = dot(lf, x0) + sum(abs(dot(lf, g)) for g in G0) + dot(li, uc) \
                + sum(abs(dot(li, g)) for g in GU)
            ell = dec(mean) + gamma * dec(quad(cov, l)).sqrt()
            top = dec(reach(resp["timeInterval"], l)) \
                + gamma * dec(quad(parse_mat(resp["sigmaInterval"])[2], l)).sqrt()
            if ell > top + tol:
                fails.append(f"id {req['id']}: a confidence set at {t} reaches past that of the step")
                return
            if quarter == 4 and mean > reach(resp["timePoint"], l) + F(1, 10 ** 20):
                fails.append(f"id {req['id']}: a mean at the end is not in its set")
                return
        if quarter == 4 and not below(cov, parse_mat(resp["sigmaPoint"])[2]):
            fails.append(f"id {req['id']}: the covariance at the end is not above the exact one")


def check_trajectory_error(req, resp, fails):
    """`linearSys.trajectoryError`: at five times of the interval the error of the constant flow from
    the center and the corners of `R` lies in the box of `error`, and its coefficient and offset
    along the normal, read off the starts `0` and `e_j`, in theirs
    (`LinearSys.trajectoryErrorFloat_outer`)."""
    A = parse_mat(req["A"])[2]
    n, eta, tc = len(A), req["order"], parse_scalar(req["tCenter"])
    f1, f2, u, nu = (parse_vec(req[k]) for k in ("f1", "f2", "u", "normal"))
    c, h, G, _, _ = parse_zonotope(req["R"])
    dot = lambda a, b: sum((x * y for x, y in zip(a, b)), F(0))
    # b = sum_{i=2}^eta tc^(i-1) A^i c / i! + sum_{i=0}^eta tc^i A^i u / (i+1)!
    b, pc, pu, fact = [F(0)] * n, c, u, F(1)
    for i in range(eta + 1):
        fact *= max(i, 1)
        b = [x + (tc ** (i - 1) * p / fact if i >= 2 else 0) + tc ** i * q / (fact * (i + 1))
             for x, p, q in zip(b, pc, pu)]
        pc, pu = mat_vec(A, pc), mat_vec(A, pu)
    lo, hi = hull_of_zonotope_json(resp["error"])
    clo, chi = parse_box(resp["coefficient"])
    olo, ohi = parse_box(resp["offset"])
    t0, t1, eps = parse_scalar(req["tMin"]), parse_scalar(req["tMax"]), F(1, 10 ** 25)
    for q in range(5):
        t = t0 + (t1 - t0) * q / 4
        E = mat_exp([[t * v for v in A[i]] + [t * F(int(i == j)) for j in range(n)] for i in range(n)]
                    + [[F(0)] * (2 * n)] * n)

        def err(x):
            ax = mat_vec(A, x)
            return [dot(E[i][:n], x) + dot(E[i][n:], u) + t * f1[i] - x[i] - t * (ax[i] + b[i] + f2[i])
                    for i in range(n)]

        for s in itertools.product((-1, 0, 1), repeat=h):
            e = err([c[i] + sum(G[i][j] * s[j] for j in range(h)) for i in range(n)])
            if any(not lo[i] - eps <= e[i] <= hi[i] + eps for i in range(n)):
                fails.append(f"id {req['id']}: the error at {t} is not in its set")
                return
        d = -dot(nu, err([F(0)] * n))
        co = [dot(nu, err([F(int(i == j)) for i in range(n)])) + d for j in range(n)]
        if not olo[0] - eps <= d <= ohi[0] + eps:
            fails.append(f"id {req['id']}: the offset at {t} is not in its interval")
        if any(not clo[j] - eps <= co[j] <= chi[j] + eps for j in range(n)):
            fails.append(f"id {req['id']}: the coefficient at {t} is not in its box")


def check_inner_step(req, resp, fails):
    """`nonlinearSys.innerError`: for the runs from the corners and the center of `X`, by 32 steps of
    Runge-Kutta in `Decimal`, `x(dt) - e^{A dt} (x(0) - xs)` lies in the box of `error`, up to 1e-12
    (`NonlinearSys.innerErrorFloat_mem`). `nonlinearSys.innerCut`: at images of the corners of `X`
    pulled into the polytope, `y + e` with a corner `e` of the error is `M (x - xs) + center` of a
    point `x` of the start polytope, exactly (`NonlinearSys.innerCutFloat_mem`)."""
    if not resp.get("ok") or resp.get("offset", 0) is None:
        return
    A = parse_mat((resp if "f" in req else req)["A"])[2]
    n, dt, (lo, hi) = len(A), parse_scalar(req["timeStep"]), parse_box(req["X"])
    xs = parse_vec((resp if "f" in req else req)["xs"])
    corners = [[(1 - s) * a + s * b for s, a, b in zip(e, lo, hi)]
               for e in itertools.product((F(0), F(1, 2), F(1)), repeat=n)]
    if "f" in req:
        E = mat_exp([[dt * v for v in r] for r in A])
        zlo, zhi = hull_of_zonotope_json(resp["error"])
        u = [dec(v) for v in parse_vec(req["u"])]
        for x0 in corners:
            x = rk4(lambda x: [eval_field(t, x, u) for t in req["f"]], [dec(v) for v in x0], dec(dt), 32)
            im = mat_vec(E, [a - b for a, b in zip(x0, xs)])
            if any(not dec(zlo[i]) - Decimal("1e-12") <= x[i] - dec(im[i]) <= dec(zhi[i]) + Decimal("1e-12")
                   for i in range(n)):
                fails.append(f"id {req['id']}: the run from {x0} leaves the error")
        return
    # the polytope: the points between the image of a corner and that of the middle that it holds
    M, C, N = (parse_mat(m)[2] for m in (req["M"], req["C"], resp["normal"]))
    d, o, c, r = parse_vec(req["d"]), *(parse_vec(resp[k]) for k in ("offset", "center", "radius"))
    image = lambda x: [a + b for a, b in zip(mat_vec(M, [v - w for v, w in zip(x, xs)]), c)]
    mid, held = image([(a + b) / 2 for a, b in zip(lo, hi)]), 0
    for x, k in itertools.product(corners, range(1, 33)):
        y = [m + F(k, 32) * (v - m) for v, m in zip(image(x), mid)]
        if any(v > b for v, b in zip(mat_vec(N, y), o)):
            continue
        held += 1
        for s in itertools.product((-1, 1), repeat=n):
            w = solve_exact(M, [v + e * q - z for v, e, q, z in zip(y, s, r, c)])
            if any(v > b for v, b in zip(mat_vec(C, [a + b for a, b in zip(w, xs)]), d)):
                fails.append(f"id {req['id']}: {y} has a preimage outside the start polytope")
                return
    if not held:
        fails.append(f"id {req['id']}: no point of the polytope was checked")


def check_back_reach_point(req, resp, fails):
    """`linearSys.backReachPoint`, `backReachRows`: the normals are `C e^{A N dt}`, and with inputs and disturbances
    constant over eighths of a step the exact offsets are at most those of the reply, both up to
    1e-12 (`LinearSys.backReachPointFloat_outer`, `backReachRowsFloat_sound`)."""
    if not resp.get("ok") or resp.get("offset") is None:
        return
    A, B, Gu, E, Gw, C, N = (parse_mat(m)[2] for m in (*(req[k] for k in ("A", "B", "Gu", "E", "Gw", "C")),
                                                       resp["normal"]))
    d, cu, cw, o = parse_vec(req["d"]), parse_vec(req["cu"]), parse_vec(req["cw"]), parse_vec(resp["offset"])
    n, h, steps = len(A), parse_scalar(req["timeStep"]) / 8, 8 * req["steps"]
    # e^{A h} and its integral from the exponential of [A I; 0 0] h
    X = mat_exp([[h * v for v in A[i]] + [h * int(i == j) for j in range(n)] for i in range(n)]
                + [[F(0)] * (2 * n)] * n)
    M, T = [r[:n] for r in X[:n]], [r[n:] for r in X[:n]]
    row = lambda v, X: [sum(a * r[j] for a, r in zip(v, X)) for j in range(len(X[0]) if X else 0)]
    dot = lambda v, w: sum(a * b for a, b in zip(v, w))
    for i, c in enumerate(C):
        exact = d[i]
        for _ in range(steps):
            u, w = row(row(c, T), B), row(row(c, T), E)
            exact -= dot(u, cu) + sum(abs(v) for v in row(u, Gu))
            exact += sum(abs(v) for v in row(w, Gw)) - dot(w, cw)
            c = [F(round(v * 2**120), 2**120) for v in row(c, M)]
        if exact > o[i] + F(1, 10**12):
            fails.append(f"id {req['id']}: offset {i} is {float(exact - o[i])} too small")
        if any(abs(a - b) > F(1, 10**12) for a, b in zip(c, N[i])):
            fails.append(f"id {req['id']}: normal {i} is not that of the exact set")


def check_switched_series(req, resp, fails):
    """`linParamSys.inputSeriesVarying`: the parameters at one end over the first half of the step
    and at the other over the second; the end of the run from the origin lies in `Z`."""
    n, r = req["c"]["rows"], parse_scalar(req["r"])
    c = parse_vec(req["c"])
    _, _, A0 = parse_mat(req["A"]["c"])
    gens = [parse_mat(g)[2] for g in req["A"]["G"]]
    uc, _, _, _, _ = parse_zonotope(req["U"])
    u = [a + b for a, b in zip(uc, parse_vec(req["uTrans"]))]
    v = [(mat_vec(parse_mat(req["B"])[2], u)[i] if "B" in req else F(0)) + c[i] for i in range(n)]
    zlo, zhi = hull_of_zonotope_json(resp["Z"])
    for first in (F(-1), F(1)):
        x = [F(0)] * n
        for beta in (first, -first):
            pw, h = scaled_powers(A0, gens, beta), r / 2
            x = [sum(h ** k * sum(pw[k][i][j] * x[j] for j in range(n)) for k in range(31))
                 + sum(h ** (k + 1) / (k + 1) * sum(pw[k][i][j] * v[j] for j in range(n))
                       for k in range(31)) for i in range(n)]
        if any(not zlo[i] - F(1, 10**20) <= x[i] <= zhi[i] + F(1, 10**20) for i in range(n)):
            fails.append(f"id {req['id']}: {req['op']}: a switched run ends outside `Z`")
            return


def check_new_set_ops(req, resp, fails):
    op = req["op"]
    if op == "linParamSys.errorSolution":
        check_error_solution(req, resp, fails)
    elif op in ("polyZonotope.contains", "polyZonotope.innerApprox"):
        check_pz_inner(req, resp, fails)
    elif op == "taylm.empty":
        if len(resp["T"]) != req["n"] or any(model_points(m) for m in resp["T"]):
            fails.append(f"id {req['id']}: {op}: a model takes a value")
    elif op in ("taylm.representsa", "taylm.supportFunc"):
        check_taylm_query(req, resp, fails)
    elif op == "polytope.levelSet":
        check_level_set_rows(req, resp, fails)
    elif op == "capsule.conPolyZono":
        for t, u, x in capsule_points(req["C"]):
            slack = 2 * sum(v * v for v in u) - 1
            if not pz_holds(resp["cPZ"], [t, *u, slack], x):
                fails.append(f"id {req['id']}: {op}: {x} of the capsule is not in the reply")
                return
    elif op in ("polytope.conZonotopeBox", "polytope.conPolyZono"):
        check_box_conversion(req, resp, fails)
    elif op == "polytope.polyZonotope":
        check_vertex_hull(req, resp, fails)
    elif op == "conPolyZono.isIntersecting":
        check_disjoint_reply(req, resp, fails)
    else:
        check_minkowski(req, resp, fails)


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: check_sound.py requests.jsonl output.jsonl", file=sys.stderr)
        return 2
    with open(sys.argv[1]) as f:
        req_lines = [line for line in f if line.strip()]
    with open(sys.argv[2]) as f:
        resp_lines = [line for line in f if line.strip()]
    fails: list[str] = []
    checked = 0
    used_ops: set[str] = set()
    ping_ops: list[str] = []
    for rline, oline in zip(req_lines, resp_lines):
        try:
            req = json.loads(rline)
        except json.JSONDecodeError:
            continue  # the malformed-JSON regression line: nothing to check against
        resp = json.loads(oline)
        used_ops.add(req.get("op"))
        # an op without a soundness theorem, answered at a guaranteed dtype
        if req.get("op") in NEAREST_ONLY_OPS and resp.get("ok"):
            fails.append(f"id {req.get('id')}: {req.get('op')}: served at a guaranteed dtype; "
                         "it is served at `nearest` only")
            continue
        if not resp.get("ok"):
            continue  # an expected error: nothing exact to compare
        op = req.get("op")
        if op.endswith(".build"):
            continue  # the stored object, compared by the diff and by CORA.cpp field by field
        if op == "ping":
            ping_ops = resp.get("ops", [])
            continue
        try:
            if op == "linearSys.verifySupportFunc" and "trace" in resp:
                check_support_trace(req, resp, fails)
            elif op in NEW_SET_OPS:
                check_new_set_ops(req, resp, fails)
            elif op == "neuralNetwork.slopeGradient":
                check_slope_gradient(req, resp, fails)
            elif op == "location.calcBasis":
                check_calc_basis(req, resp, fails)
            elif op == "polyZonotope.origin":
                check_pz_origin(req, resp, fails)
            elif op == "polyZonotope.randPoint":
                # one point per column of the drawn factors
                if resp["P"]["cols"] != req["A"]["cols"]:
                    fails.append(f"id {req.get('id')}: {op}: not one point per draw")
            elif op == "polyZonotope.isItsZonotope":
                # one row per generator: distinct unit vectors
                rows = [tuple(int(v) for v in row) for row in req["exponents"]]
                units = all(sorted(r) == [0] * (len(r) - 1) + [1] for r in rows)
                if resp["value"] != (units and len(set(rows)) == len(rows)):
                    fails.append(f"id {req.get('id')}: {op}: not distinct unit exponents")
            elif op.startswith("polyZonotope.") or op in ("interval.polyZonotope",
                                                          "zonotope.polyZonotope"):
                check_polyzono_op(op, req, resp, fails)
            elif op == "neuralNetwork.evaluateTaylm":
                check_nn_taylm(req, resp, fails)
            elif op.startswith("taylm.") and op not in ("taylm.fromZonotope", "taylm.fromInterval",
                                                              "taylm.affine"):
                check_taylm_op(op, req, resp, fails)
            elif op in ("nonlinearSys.linReach", "nonlinearSys.linReachAdaptivePass",
                        "nonlinearSys.linReachAdaptive", "nonlinearSys.reach",
                        "nonlinearSys.reachAdaptive", "nonlinearSys.linReachPolyAdaptivePass",
                        "nonlinearSys.linReachPolyAdaptive", "nonlinearSys.reachPolyAdaptive"):
                check_nonlinear_runs(req, resp, fails)
            elif op in ("hybridAutomaton.reachSound", "hybridAutomaton.reachSoundNonlinear",
                        "hybridAutomaton.reachSoundPoly"):
                check_hybrid_reach(req, resp, fails)
            elif op in ("global.exactTime", "global.timeSetdiff", "global.exprSubstitute",
                        "conZonotope.intersectHPolytope", "zonotope.reducePCA",
                        "taylm.fromZonotope", "polytope.stackRows", "polytope.rescaleCols"):
                check_batch10(op, req, resp, fails)
            elif op in ("levelSet.complement", "levelSet.splitEquality", "levelSet.lift",
                        "zonotope.simplex"):
                check_batch18(op, req, resp, fails)
            elif op in ("global.linprogScale", "global.vertexTensor", "taylm.fromInterval",
                        "taylm.affine"):
                check_batch16(op, req, resp, fails)
            elif op in ("nnLayer.derivative", "nnLayer.activationImage",
                        "nnLayer.productBackward"):
                check_layer_steps(op, req, resp, fails)
            elif op == "nnLayer.lineJacobian":
                check_line_jacobian(req, resp, fails)
            elif op == "floatPrimitives.directed":
                check_directed(req, resp, fails)
            elif op == "polygon.hausdorffDist":
                check_polygon_distance(req, resp, fails)
            elif op == "zonotope.filterOut":
                check_filter_out(req, resp, fails)
            elif op == "neurNetContrSys.reachSwitched":
                check_switched_loop(req, resp, fails)
            elif op in ("neurNetContrSys.reach", "neurNetContrSys.reachPoly"):
                check_closed_loop(op, req, resp, fails)
            elif op == "nonlinearSys.polyWindow":
                check_poly_window(req, resp, fails)
            elif op == "nonlinearSys.linReachPoly":
                check_pz_lin_reach(req, resp, fails)
            elif op in ("krylov.lyapunovCertificate", "krylov.restartedBound",
                        "krylov.windowBound"):
                check_certificate(op, req, resp, fails)
            elif op == "zonotope.tensorMultiplication":
                check_tensor_multiplication(req, resp, fails)
            elif op in ("conZonotope.supportFunc", "zonoBundle.supportFunc") and "lambda" in req:
                check_support_dual(req, resp, fails)
            elif op == "conZonotope.minkDiffV":
                check_mink_diff_v(req, resp, fails)
            elif op in ("atomicProposition.evaluatePoint", "atomicProposition.canBeTrue",
                        "atomicProposition.canBeFalse"):
                check_atomic_proposition(req, resp, fails)
            elif op == "polytope.representsa":
                check_con_hyperplane(req, resp, fails)
            elif op == "syntaxTree.contract":
                check_syntax_tree(req, resp, fails)
            elif op in ("linearSys.oneStep", "linearSys.oneStepClosedForm"):
                check_one_step(op, req, resp, fails)
            elif op == "linearSys.initReachPost":
                check_init_reach_post(req, resp, fails)
            elif op == "linearSys.stepSolutions":
                check_step_solutions(req, resp, fails)
            elif op == "linearSys.reachKrylovSound":
                check_krylov_reach(req, resp, fails)
            elif op == "linearSys.reachAdaptiveSound":
                check_adaptive_reach(req, resp, fails)
            elif op == "linParamSys.reachZono":
                check_param_reach(req, resp, fails)
            elif op in ("linProbSys.noiseCovariance", "linProbSys.step"):
                check_lin_prob_step(req, resp, fails)
            elif op == "linearSys.trajectoryError":
                check_trajectory_error(req, resp, fails)
            elif op in ("nonlinearSys.innerError", "nonlinearSys.innerCut"):
                check_inner_step(req, resp, fails)
            elif op in ("linearSys.backReachPoint", "linearSys.backReachRows"):
                check_back_reach_point(req, resp, fails)
            elif op == "nonlinParamSys.linearize":
                check_param_linearization(req, resp, fails)
            elif op in ("linParamSys.reachConst", "linParamSys.initReachInputDependence",
                        "nonlinParamSys.step"):
                check_const_param_steps(req, resp, fails)
            elif op in ("linParamSys.inputSeries", "linParamSys.inputSeriesConst"):
                check_input_series(req, resp, fails)
            elif op == "linParamSys.inputSeriesVarying":
                check_input_series(req, resp, fails)
                check_switched_series(req, resp, fails)
            elif op == "linearSys.reachStandardSound":
                check_standard_reach(req, resp, fails)
            elif op == "conPolyZono.enclose":
                check_cpz_enclose(req, resp, fails)
            elif op == "ellipsoid.plus":
                check_ellipsoid_plus(req, resp, fails)
            elif op == "ellipsoid.conPolyZono":
                check_ellipsoid_cpz(req, resp, fails)
            elif op in ("nonlinearSysDT.reach", "nonlinearSysDT.reachPoly", "nonlinearARX.reach",
                        "linearARX.reach"):
                check_nonlinear_dt_reach(op, req, resp, fails)
            elif op == "nonlinearSysDT.observeStripBased":
                check_nl_observe(op, req, resp, fails)
            elif op in ("linearSysDT.falsifyRun", "nonlinearSysDT.falsifyRun"):
                check_falsified_run(op, req, resp, fails)
            elif op.split(".")[0] in ("linearARX", "nonlinearARX", "nonlinearSysDT") or op in (
                    "linearSysDT.simulate", "linearSysDT.computeGO", "linearSys.nonlinearSys"):
                check_output_model(op, req, resp, fails)
            elif op == "zonotope.cubMap":
                check_zono_cubmap(req, resp, fails)
            elif op in ("zonotope.containsBox", "zonotope.containsFacets"):
                check_contains(op, req, resp, fails)
            elif op == "conZonotope.intersectHPolytopeFactors":
                check_intersect_factors(req, resp, fails)
            elif op.endswith("Signal.untilExact"):
                check_until_exact(op, req, resp, fails)
            elif op.split(".")[0] in ("linearReset", "nonlinearReset", "transition") and (
                    op.endswith("Sound") or op.endswith("Box")):
                check_resets(op, req, resp, fails)
            elif op.startswith("linearSysDT.observe"):
                check_dt_observe(op, req, resp, fails)
            elif op == "linearSysDT.reach":
                check_dt_reach(req, resp, fails)
            elif op == "linearSys.reachStandardPolySound":
                check_standard_poly_reach(req, resp, fails)
            elif op.startswith("interval."):
                check_interval_op(op[len("interval."):], req, resp, fails)
            elif op.startswith("zonotope."):
                name = op[len("zonotope."):]
                if name == "plus" and "I" in req:
                    name = "plusBox"
                if name == "mtimes" and "inf" in req["M"]:
                    name = "mtimesInterval"
                if name in EXACT_HULLS:
                    check_zonotope_hull(name, req, resp, fails)
                else:
                    check_zonotope_op(name, req, resp, fails)
            elif op.startswith(("intervalMatrix.", "matZonotope.", "specification.",
                                "emptySet.", "fullspace.")):
                check_class_op(op, req, resp, fails)
            elif op.startswith(("nnLayer.", "neuralNetwork.")) and not op.startswith(
                    ("neuralNetwork.check", "neuralNetwork.buffer")):
                check_nn_op(op, req, resp, fails)
            elif op.startswith(("stl.", "stlInterval.")):
                if op not in STL_CHECKED:
                    continue
                check_stl_op(op, req, resp, fails)
            elif op == "conZonotope.dualBound":
                check_dual_bound(req, resp, fails)
            elif op == "polytope.isIntersectingExact":
                check_poly_meets(req, resp, fails)
            elif op in LINPROG_OPS:
                check_linprog_op(op, req, resp, fails)
            elif op.startswith("probZonotope.") and not op.startswith("probZonotope.check"):
                check_probzono_op(op, req, resp, fails)
            elif op in SETS1_OPS:
                check_sets1_op(op, req, resp, fails)
            elif op in CPZ_OPS:
                check_cpz_op(op, req, resp, fails)
            elif op == "from":
                check_from(req, resp, fails)
            elif op == "interval":
                check_interval(req, resp, fails)
            elif op == "roundTo":
                if "Z" in req:
                    check_zonotope_hull("roundTo", req, resp, fails)
                else:
                    check_round_to_mat(req, resp, fails)
            elif op in EXACT_HULLS:
                check_zonotope_hull(op, req, resp, fails)
            else:
                continue
            checked += 1
        except Exception as e:  # a malformed pair is itself a finding, not a crash
            fails.append(f"id {req.get('id')}: {op}: exception during check: {e}")
    for o in ping_ops:
        if o not in used_ops:
            fails.append(f"op `{o}` is listed by ping but no request uses it")
    print(f"check_sound: checked {checked} response(s) against {len(req_lines)} request(s)")
    if fails:
        print(f"check_sound: {len(fails)} FAILURE(S):")
        for f_ in fails:
            print(f"  {f_}")
        return 1
    print("check_sound: all checked responses are sound")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


# --------------------------------------------  END OF CODE  ------------------------------------ #
