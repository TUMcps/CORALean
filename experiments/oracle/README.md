# `lake exe oracle`

A JSON-lines, persistent-process oracle over CORALean's verified, outward-rounded
float sets, for `CORA.cpp` to spawn and query. The full protocol is documented in
`src/CORALean/Examples/Oracle.lean`'s module docstring and the docstrings of the
files under `src/CORALean/Examples/Oracle/`; this file is the human-facing summary
and the build/run commands.

## Build and run

```sh
lake build oracle          # links the executable
lake exe oracle            # runs it, reading requests from stdin
```

The binary lands at `.lake/build/bin/oracle` (`oracle.exe` on Windows).

Without linking, the interpreter backend `experiments/README.md` documents for
`bench` works here too, and is what `selftest.sh` uses in CI (`.gitlab-ci.yml`):

```sh
lake env lean --run src/CORALean/Examples/Oracle.lean < requests.jsonl
```

## `lake exe oracle-unsound`

The same protocol and ops, plus the dtype `nearest`: native binary64 with round-to-nearest in both
directions and WITHOUT guarantees, which is what CORA computes with. It exists to compare a CORA.cpp
run bit for bit with the same arithmetic, so that a difference can only be an algorithmic one. It is
a separate executable under `Examples/Bench/` because `nearest` rests on the false axiom of
`NearestUnsound/Axioms.lean`, which the sound `oracle` must never reach. `roundTo` is not offered for
it. Self-test: see the header of `selftest.sh` (`requests-unsound.jsonl`, `expected-unsound.jsonl`).

The upward square root, `sqrtUp`, is a field of the float structure: Newton's iteration by default, and
at `nearest` the machine's correctly rounded `Float.sqrt` (`FloatOps.sqrtUpOverride`), as CORA, CORA.cpp
and numpy compute it. So `normUp`, `Ellipsoid.radius`, `interval.sqrt` and everything built on them agree
with IEEE `sqrt` bit for bit at `nearest`; the number of Newton steps `p` is then ignored. The sound dtypes
keep Newton.

The elementary functions are such a field too (`FloatOps.elemOverride`): at `nearest`, `sin`, `cos`, `exp`,
`log`, `tan` and `atan` are the machine's (libm's) result at both interval endpoints, as in CORA, CORA.cpp
and numpy, instead of CORALean's bracketing series; the tuning parameters `p`, `k` are then ignored. That is
`interval.sin`, `.cos`, `.exp`, `.log`, `.tan`, `.atan` and `nonlinearSys.*` at `nearest`, and it costs a
fraction of the series (the 2-state `sin` fixture 3008 of `nonlinearSys.reach` went from 3.3 s to the order
of 0.4 s). The law for it is a field of the false axiom of `Axioms`; the sound dtypes keep the series.
`pow` with a real exponent has no float definition (`Interval.power` is for integers) and is not served.

`sin` and `cos` over a box `[l, u]` (`cosRange`, `sinRange`), `m = half(l + u)`, `r = max(u - m, m - l)`, `g` the function
and `g'` its derivative, all at floats: where `|g'(m)| >= r` (certified) `g` is monotone and the range is that of the end
values. Else where `g(m) - r >= 0` the box is on an arch above zero: the end values again if `g'(l) <= 0` or `g'(u) >= 0`,
else `[min(g(l), g(u)), 1]`; where `g(m) + r <= 0`, below zero, the same mirrored, with `[-1, max(g(l), g(u))]`. Only what is
left, a box around an extremal point and near a zero, is `[max(-1, g(m) - r), min(1, g(m) + r)]`. At `nearest` this is CORA.cpp's
range wherever one of the first cases holds.

Every strict test of a float operation is the dtype's own `ltStrict`, a field of `FloatOps`: for the
sound dtypes `a` plus `2^-64`, rounded up, is at most `b`, a strict order wherever `addUp` rounds
up. At `nearest` that sum rounds back to `a` for every `a` above about `2^-11`, so the default would
read `a < a` as true; `nearest` therefore uses the machine's `<` (`NearestDyadic p`: `a <= b` and
not `b <= a`). Every op that tests strictness (`interval.isFullDim`, `lt`, `dirac`, `atan2`,
`mrdivide`, `boundaryPoint`, `isIntersecting`, `sqrt`, `representsa`, the zonotope, constrained
zonotope, zonotope bundle, polytope, ellipsoid and capsule counterparts) answers a degenerate or
tiny operand correctly at `nearest`: `isFullDim` of the point `[0.5, 0.5]` is `false` (it was
`true`), `dirac` of `[2^-100, 1]` is exactly `0` (the box misses `0`). The sound dtypes answer as
before.

## Release binaries

A release, cut by pushing a tag `vX.Y.Z`, carries the linked Linux x86_64 executables as
`oracle-linux-x86_64` and `oracle-unsound-linux-x86_64`, each with a checksum file
(`oracle-linux-x86_64.sha256`, `oracle-unsound-linux-x86_64.sha256`, for `sha256sum -c`).

On a tag pipeline `.gitlab-ci.yml`'s `release-oracle-build` links both, runs both self-tests against
the linked binaries, and uploads the four files to the project's Generic Package Registry
(`scripts/build/release-oracle.sh`; `DRY_RUN=1 OUT=<dir> sh scripts/build/release-oracle.sh` runs it locally
without the upload). `release-oracle` then creates the GitLab release linking them, its description
listing each binary's `ldd` output, sha256 and the minimum glibc it needs.

## Protocol summary

One JSON object per line on stdin, one line of `{"ok":true, ...}` or
`{"ok":false,"error":"..."}` on stdout, flushed after each; an optional request
`"id"` is echoed back either way. Stateless: every request carries every
operand it needs. A malformed line gets an error response, not a crash, and the
process exits `0` at EOF.

Every request names an `"op"` and, except `"ping"`, a `"dtype"`:

- `binary64`: alias for `ieee:binary64`, the axiom-free `IEEE` instance, never hardware `Float`.
- `ieee:binary64|binary32|binary16|binary8|binary4`.
- `dyadic:<p>`: `p`-bit significand, unbounded exponent.
- `fixedpoint:<k>`: `k` decimal fractional digits.

`"ping"` answers with the valid `dtype` forms,
every `op` name, and CORALean's own version: `"version"`, its short commit,
and `"dirty"`, whether its working tree has uncommitted changes. Both are
resolved from where the oracle itself was built or run from, never the
caller's current directory, so a client that spawns the oracle from its own
repository (`CORA.cpp`, for instance) still gets CORALean's revision rather
than its own. `"unknown"`/`false` if no CORALean checkout can be found at all
(`src/CORALean/Examples/Oracle/GitInfo.lean`).

Scalars are `"m*2^e"` (or a plain integer, or an integer-valued JSON number) on
the way in, normalised `"m*2^e"` on the way out -- except `fixedpoint:<k>`,
whose values are decimal and generally not dyadic once rounded (`0.01 + 0.01 =
1/50`), so its output uses `"m*10^e"` instead (`m` not a multiple of `10`,
`"0*10^0"` at zero), documented in `Oracle/Dtype.lean`. The client is
stateless and sends values it received back, so every value the oracle
outputs is also accepted as input: `"m*10^e"` at `e ≥ 0` is accepted
everywhere, being an integer. One exception: a NaN, which an overflow can leave
in a result, is written `"nan"`, never as a number, and is not an input.

At `e < 0` it is accepted only where the dtype
is `fixedpoint:<k>` (decimal fractions with a genuine `5` in the denominator
are generally not exact in binary, `1/50` again). `ieee`/`dyadic` refuse it
with a clear error, and so does `roundTo`, whose inputs are otherwise
arbitrary exact scalars. The library's directed rounding takes a `Dyadic`
mantissa, not a general rational, so there is nothing sound to round it with
outside `fixedpoint`. Matrices are `{"rows","cols","data"}` row-major; a
vector is the `cols = 1` case. A zonotope is `{"c","G","E"}`, `E` the error
box. Every input must be exactly representable in the dtype except `roundTo`'s
own inputs, which are arbitrary exact scalars.

## `linearSysReach`

Runs `LinearSys.reachFloat`: the time-point sets `R_0 = X0, …, R_N` by
`Rₖ₊₁ = reduce([e^{AΔt}] Rₖ, ρ)` (Girard reduction to `zonotopeOrder` after
every step, never on the windows), and window `k`'s time-interval set from
`Rₖ` by `linComb(Rₖ, [e^{AΔt}] Rₖ) ⊞ [F] Rₖ`, `[e^{AΔt}]` the interval matrix
exponential (`η` raised from `taylorTerms` until admissible) and `[F]` its
Lagrange-remainder correction matrix -- CORA's `linearSys/reach` with
`linAlg='standard'` and `taylorTerms`/`zonotopeOrder` fixed rather than
re-tuned per step. `LinearSys` here carries no input term, so a nonzero `B`/`U`
is refused as `not supported`; `N := tFinal / timeStep`, computed as an exact
rational and required to be a nonnegative integer, and `timeStep` itself is
read into the dtype exactly, never rounded, since it is `reachFloat`'s own `Δt`.
The request's `X0` and `tFinal` reach `reachFloat` as CORA's `params` (`R0`,
`tFinal`, `tStart = 0`), and `timeStep`, `taylorTerms` and `zonotopeOrder` as its
`options`, same names; `reachFloat` derives `N` itself and would refuse the same
ratio, which the oracle refuses first, by name.

## Ops

Besides `ping`, `from`, `roundTo` and `linearSysReach` (above) the oracle serves the float operations
of `Interval` and `Zonotope`, as `interval.<name>` and `zonotope.<name>` (`Ops/IntervalOps.lean`,
`Ops/ZonotopeMethods.lean`), and of the further classes below as `<class>.<name>`
(`Ops/<Class>Ops.lean`, wire shapes in `Ops/SetCodec.lean`). `ping` lists every name. Each op is a thin adapter: it parses the
operands, calls the float definition named below and prints the result.

The earlier zonotope ops `mtimes`, `mtimesInterval`, `plus`, `plusBox`/`plusInterval`, `linComb`,
`reduce`, `interval` and `enclosure` keep their unprefixed names, request and response unchanged,
and are also `zonotope.<name>`. A name only one class serves works without its prefix (`sin`).
A trailing `_` is dropped (`contains_`). A name both classes serve is refused until prefixed.
Zonotope `reduce` takes `method` `girard` or `combastel` with `order`, or `adaptive` with
`diagpercent` and `p` (CORA's `reduce(Z,'adaptive',diagpercent)`, `Zonotope.reduceAdaptive`).

Conventions common to all of them:

* An interval is `{"inf","sup"}` (two column vectors, or two matrices of one shape for an interval
  matrix), a zonotope `{"c","G","E"}`. The first operand is `I` (`Z`), the second `I2` (`Z2`).
  An empty box of dimension `n >= 1` is `{"empty":true,"n":n}` or bounds without columns,
  `{"inf":{"rows":n,"cols":0,"data":[]},"sup":{"rows":n,"cols":0,"data":[]}}` (CORA.cpp's); it is read
  as `Interval.empty n`, `inf = 1 > 0 = sup`. Dimension 0 holds no empty box and is refused.
* A set result is `I` or `Z` (`I1`/`I2`, `Z1`/`Z2` for a split); a scalar, a vector or a Boolean is
  `value`; a few named ones are `contains`, `disjoint`, `radiusSq`, `normSq`.
* Indices (`dims`, `dim`, `gen`, `ind`, `i`, `j`) are 0-based. `dim` of `sum` and `cat` is CORA's 1 or 2.
* A field the op does not list is refused with its name, so an unmodelled option (`method`, `cert`,
  `scaling`, ...) is an error. `tol` is accepted at `0` only, where the definition has no tolerance.
* `p` (and `k`) of the elementary functions are the tuning of the enclosure, `Global/Float`'s
  halvings and series terms; CORA has no such argument, so they are required.
* `contains = true` and `disjoint = true` are proofs (`Contains`, `IsDisjoint`); `false` says only
  that none was found. An unbounded side of `lift`, `Inf` and `dirac` prints `"-inf"` / `"inf"`.

Interval ops (fields besides `I`; result `I` unless said):

| op | fields | float definition |
|---|---|---|
| `abs`, `uminus`, `uplus`, `sign`, `round` | | `Interval.abs`, `.uminus`, `.uplus`, `.sign`, `.round` |
| `sqrt`, `exp`, `sin`, `cos`, `sinh`, `cosh`, `tanh` | `p` | `Interval.sqrt`, ... |
| `tan` | `p` | `Interval.tan`; `I`, a coordinate whose range is not certified free of poles `k pi + pi/2` is `"-inf"` / `"inf"` (below) |
| `log`, `asin`, `acos`, `atan`, `asinh`, `acosh`, `atanh` | `p`, `k` | `Interval.log`, ... |
| `atan2` | `I2`, `p`, `k` | `Interval.atan2` |
| `enlarge` | `factor` | `Interval.enlarge` |
| `power` | `exponent` | `Interval.power` |
| `rdivide` | `I2` | `Interval.rdivide` |
| `mrdivide` | `d` | `Interval.mrdivide` |
| `plus` | `I2` | `Interval.plus` (vectors), `Interval.matPlus` (matrices) |
| `minus`, `times`, `or`, `convHull`, `minkDiff`, `min`, `max` | `I2` | `Interval.minus`, `.times`, `.or`, `.convHull`, `.minkDiff`, `.min`, `.max` |
| `minkDiff` | `Z` (a zonotope), the subtrahend | `Interval.minkDiffSupport` at `Zonotope.boundDot` along `±e_i`, inner (`minkDiffSupport_inner`); fixtures 12604, 12605 |
| `and` | `I2` | `Interval.intersection` |
| `enclose` | `I2` | `Interval.linComb` |
| `le`, `lt`, `isequal` | `I2`, `tol` | `Interval.le`, `.lt`, `.isequal`; `value` |
| `isFullDim` | `tol` | `Interval.isFullDim`; `value` |
| `isBounded` | `tol` | constant `true`, `Interval.isCompact_toSet`; `value` |
| `representsa` | `type` (`emptySet`, `point`, `origin`), `tol` | `Interval.representsa_emptySet`, `_point`, `_origin`; `value`. At `nearest` the emptiness test is the machine's `sup < inf` (see `ltStrict` below) |
| `contains`, `isIntersecting` | `I2` or `Z`, `tol` | `Contains`, `IsDisjoint` (`containsBoxOuter`, `isDisjointBoxOuter`); `contains`, `disjoint` |
| `center`, `rad`, `infimum`, `supremum` | | `Interval.center`, `.radius`, `.infimum`, `.supremum`; `value` (vector) |
| `radius`, `norm` | `type` (2), `mode` (`ub`) | `Interval.radiusSq`, `.normSq`; `radiusSq`, `normSq` |
| `volume` | | `Interval.volume`; `value` |
| `supportFunc` | `dir`, `type` (`upper`) | `Interval.boundDot`; `value` |
| `project` | `dims` | `Interval.project` |
| `lift`, `projectHighDim` | `N`, `dims` | `Interval.lift_` (`-inf`/`inf` outside), `.projectHighDim_` |
| `split` | `dim` | `Interval.splitAt`; `I1`, `I2` |
| `partition` | `splits`, `ind` | `Interval.partition` |
| `boundaryPoint` | `dir`, `start` | `Interval.boundaryPoint`; `I`, `null` if the ray stays inside |
| `cartProd` | `I2` | `Interval.stackProd` |
| `projectOnHyperplane` | `c` (unit normal column), `d` (scalar) | `ContSet.projectOnHyperplaneFloat` at `ℐ𝒱` |
| `enclosePoints` | `points` (columns), no `I` | `Interval.enclosePoints` |
| `quadMap` | `Q` (array of `n x n` matrices) | `Interval.quadMap` |
| `quadMapCora` | `Q` (array of `n x n` matrices) | `Interval.quadMapCora` (`quadMapCora_outer`): the box of `Zonotope.quadMapTri` of the box's zonotope, CORA.cpp's order |
| `mtimes` | `M` (matrix or interval matrix), `I` (box or interval matrix) | `Interval.mtimes`, `.mtimesIntervalMat`, `.matMul` |
| `transpose`, `ctranspose`, `prod`, `diag`, `kron`, `horzcat`, `vertcat` | `I2` (`kron`, `horzcat`, `vertcat`) | `Interval.transpose`, `.ctranspose`, `.prod₁` (result a `1 x n` row, as CORA's), `.diag`/`.diagVec`, `.kron`, `.horzcat`, `.vertcat` |
| `sum` | `dim` | `Interval.sum₁`, `.sum₂` |
| `cat` | `I2`, `dim` | `Interval.vertcat`, `.horzcat` |
| `mpower` | `exponent` | `Interval.matPow` |
| `tril`, `triu` | `K` (default 0) | `Interval.tril`, `.triu` |
| `empty`, `origin`, `Inf` | `n`, no `I` | `Interval.empty`, `.origin`, `.Inf` |
| `dirac` | `n` | `Interval.dirac` |
| `intervalMatrix` | `c`, `r`, no `I` | `Interval.ofCenterRadius` |
| `zonotope` | | `Interval.zonotope`; `Z` |
| `vertices` | | `Interval.vPolytope`; `V` (one column per corner), `E` |
| `reduce` | `order`, `method` | `Reduce.reduce` (`Interval.materialise`) |

Zonotope ops (fields besides `Z`; result `Z` unless said):

| op | fields | float definition |
|---|---|---|
| `abs` | | `Zonotope.abs` |
| `and` | `Z2` | `Zonotope.and_` |
| `convHull`, `enclose`, `or` | `Z2` | `Zonotope.linComb` (for `or` CORA's `'linprog'` is another algorithm; the name needs the `zonotope.` prefix, `interval.or` exists) |
| `minkDiff` | `Z2`, `method`, `rho`, `M`, `mu`, `certify`, `H` | `method` `rep`: `Zonotope.minkDiffRep` (`M`, a `Z.h x Z2.h` matrix writing `Z2`'s generators in `Z`'s, `rho` the margin shrink factor), `aligned`: `Zonotope.minkDiffAligned` (`rho`, equal generator counts), `stretch`: `Zonotope.minkDiffStretch` at `mu` (one factor per generator of `Z`), with `certify` true `Zonotope.minkDiffStretchInner`. `H` defaults to `Zonotope.rightInvCandidate`. `Z` is the difference, `null` where the inner check fails |
| `reduceUnderApprox` | `Gr`, `H` | `Zonotope.reduceUnderApprox`, the solver's proposal `opt` being `Gr` (`n x h'` generators; absent: none). `Z` is the certified inner zonotope or the center point |
| `reducePCA` | `U` (`n x n`, a proposed axis per column) | `Zonotope.reducePCA`: with `r_k` the reach of the generators along `U_k`, `q_k` the bound of row `k` of `1 - U' U` and `B = max r`, the box of half-widths `r_k + q_k (B + B)` along `U`; `Z` unchanged for at most `n` nonzero generators or `max q > 1/2`. An enclosure for every `U` (`reducePCA_outer`) |
| `reduceUnderApproxSum` | `order` | `Zonotope.reduceUnderApproxSumCora`, CORA.cpp's `reduce_under_approx` with the method `sum` in its order (`nearest` only); `Z` |
| `enlarge` | `factor` (scalar or column) | `ContSet.enlargeScalar` |
| `minus` | `v` (a point, column) | `ContSet.minusScalar` |
| `boundaryPoint` | `dir`, `start` (default the center) | `Zonotope.boundaryPoint`; `I`, the box swept from `start` to an upper bound of the exit step, `null` if no facet row bounds it; CORA's single point lies in it |
| `projectOnHyperplane` | `c` (unit normal column), `d` (scalar) | `ContSet.projectOnHyperplaneFloat` at `𝒵` |
| `cartProd` | `Z2` | `Zonotope.cartProd` |
| `box` | | `Zonotope.interval`; `I` |
| `center` | | the stored center `Z.c`; `value` |
| `compact` | `method` (`zeros`), `tol` | `Zonotope.compactZeros` |
| `constrSat` | `C`, `d` | `Zonotope.constrSat`; `value` |
| `contains` | `Z2`, `tol` | `Zonotope.containsZonotope` at `Zonotope.rightInvCandidate`; `contains` |
| `containsWitness` | `Z2`, `Gamma` (`Z.h x Z2.h`), `beta` (`Z.h`) | `Zonotope.containsZonotopeWitness` (`containsZonotopeWitness_sound`): `Z2.G = Z.G Gamma`, `Z2.c - Z.c = Z.G beta`, row sums of `[beta, Gamma]` at most 1 and nested error boxes, all decided exactly in Q, at every dtype; `contains`; fixtures 13500-13505 |
| `containsBox` | `Z2` | `Zonotope.containsZonotopeBox` (`containsZonotopeBox_sound`): `Z` has its generators along the axes, and in every row the shift of the centers plus the radius of `Z2` is at most the radius of `Z`. The error boxes nest. Decided over ℚ, so a touching set passes. Reply `contains`, where `true` proves containment; every dtype; fixtures 15704 to 15707 |
| `containsFacets` | `Z2` | `Zonotope.containsZonotopeFacets` (`containsZonotopeFacets_sound`), CORA's `'exact:polymax'` at tolerance 0: the same comparison along the normal of every `n - 1` generators of `Z`. A `Z` of rank `r < n` is tested at `r` pivot coordinates of its span, and `Z2` must meet the equations of the span. Decided over ℚ; `Z2` without generators is a point. Reply `contains`, where `true` proves containment; every dtype, small sets only; fixtures 15708 to 15713, flat `Z` 15712 and 15723 to 15730 |
| `isIntersecting` | `Z2`, `tol` | `IsDisjoint` (`isDisjointBoxBoxOuter`); `disjoint` |
| `separates` | `Z2`, `y` (`n`), `tol` (0) | `Zonotope.separates` (`separates_sound`), CORA.cpp's `aux_separates` in its order: `y'(c2 - c1)` rounded down is above the sum of `\|y'g\|` over `[G1 G2 tol I]` rounded up, plus `\|y\|` times the radii of the error boxes; `disjoint`. `true` proves that no two points of the sets are within `tol` of each other in every coordinate; every dtype; fixtures 14900-14904, 14920-14923 |
| `isIntersectingApprox` | `Z2` or `I`, `tol` | `Zonotope.isIntersectingBox` (`isIntersectingBox_sound`): the box of `Z` and the box of `Z2`, or `I`, widened by `tol`, overlap; `value`. `false` proves the sets apart; every dtype; fixtures 15610, 15611 |
| `isIntersectingExact` | `Z2`, `tol`, `norm`, `y1`, `y2` | `Zonotope.isIntersectingExact` (`isIntersectingExact_sound`), CORA.cpp's exact test from the solver's answers: `true` if `norm` is at most 1 or neither direction separates the sets; `value`. `false` proves them apart, whatever the solver gave; every dtype; fixtures 15605-15607 |
| `cubMap` | `T` (array of arrays of `n x n` matrices) | `Zonotope.cubMap` (`cubMap_outer`): one generator per monomial, `N(N+1)(N+2)/6 - 1` for `N` columns of `[c G]` (with the generators of a nonzero `E`), in CORA.cpp's order of columns and operations; before 24-December-2026 all `N³` products; fixtures 15763 to 15766 |
| `quadMap` | `Q` | `Zonotope.quadMap` |
| `quadMapTri` | `Q` | `Zonotope.quadMapTri` (CORA's `quadMap.m`: `N + N(N+1)/2` generators; below) |
| `dominantDirections` | `filterLength1`, `filterLength2` | `Zonotope.dominantDirections`; `value` (`n x n` matrix or `null`) |
| `encloseCut` | `Z2` | `Zonotope.encloseCut`: CORA.cpp's `Zonotope::enclose` in its generator order, proved an enclosure at every sound dtype (`Zonotope.encloseCut_outer`); at `nearest` its numbers with the error box `0` (fixtures 11706-11707) |
| `encloseMany` | `Zs`, `direction` (vector, no `Z`), `p` | `Zonotope.encloseMany`; `Z` or `null` |
| `enclosePoints` | `points`, `U`, `method` (`stursberg`), no `Z` | `Zonotope.enclosePointsStursberg` |
| `exactPlus` | `Z2`, `k` | `Zonotope.exactPlus` |
| `filterOut` | `Zs`, no `Z` | `Zonotope.filterOut`; `value` (indices kept; from the last cell on, one goes if a cell that is still there holds it) |
| `generatorLength` | `k` | `Zonotope.generatorLength`; `value` (vector) |
| `dH2box` | `method` (`naive`, `wgreedy`, `wopt`) | the square of the bound on the Hausdorff distance to the box (a quarter of it for `wgreedy` and `wopt`), `Zonotope.hausdorffDistBox*Sq`; `sq` |
| `intersectStrip` | `C`, `phi`, `y`, `Lambda` | `Zonotope.intersectStrip` |
| `intersectStripCora` | `C`, `phi`, `y`, `Lambda` | `Zonotope.intersectStripCora` (`intersectStripCora_outer`): the center `c + Lambda (y - C c)`, CORA.cpp's order |
| `isBounded`, `isFullDim` | `tol` | constant `true`; `Zonotope.isFullDim`; `value` |
| `isequal` | `Z2`, `tol` | `Zonotope.isequal`; `value` |
| `lift` | `N`, `dims` (a permutation, `N` the dimension) | `Zonotope.reindex` |
| `project` | `dims` | `Zonotope.project` |
| `projectHighDim` | `N`, `dims` | `Zonotope.projectHighDim_` |
| `minnorm` | `p` | `Zonotope.minnorm`; `value` or `null` |
| `zonotopeNorm` | `p` (the point, a column; no tuning) | `Zonotope.zonotopeNorm`; `value`, a lower bound on `min {‖g‖∞ \| G g = p}` that is that value for a zonotope with `n` independent generators, or `"inf"` where `p` is certified outside the span of the generators (below) |
| `zonotopeNormAt` | `p`, `a` (a direction) | `Zonotope.zonotopeNormAt` (`zonotopeNormAt_le`), `abs(a p) / sum_j abs(a g_j)` rounded down, a lower bound of the norm for every `a`; `0` for a direction orthogonal to all generators; `value` |
| `tensorMultiplication` | `M`, `perm`, `map`, `C` | `Zonotope.tensorMultiplication`; `Z` |
| `tensorMultiplication_zono` | `M` (`{"c": T, "G": [T, ...]}`), `perm`, `map`, `C` | `Zonotope.tensorMultiplication_zono`; `Z` |
| `underapproximate` | `S` (array of columns) | `Zonotope.underapproximate` at `Zonotope.rightInvCandidate`; `V`, per direction `{"plus","minus"}`, a vector or `null` (below) |
| `norm` | `type` (2), `mode` (`ub`) | `Zonotope.normSq`; `normSq` |
| `origin` | `n`, no `Z` | `Zonotope.origin` |
| `radius` | `k` | `Zonotope.radius`; `value` |
| `representsa` | `type` (`point`, `origin`, `interval`), `tol` | `Zonotope.representsa_point`, `_origin`, `Zonotope.representsaInterval` (`representsaInterval_sound`: every generator lies on one axis, decided over ℚ); `value`; fixtures 15720 to 15722 |
| `rotate` | `p`, `i`, `j`, `angle` | `Zonotope.rotate` |
| `split` | `gen` | `Zonotope.split`; `Z1`, `Z2` |
| `splitFirstGen`, `splitLongestGen` | | `Zonotope.splitFirstGen`, `.splitLongestGen`; `Z1`, `Z2` |
| `supportFunc` | `dir`, `type` (`upper`) | `Zonotope.boundDot`; `value` |
| `vertices` | | `Zonotope.polygon` (plane), `Zonotope.vPolytope` (up to `2^20` corners); `V`, `E` |

`zonotope.quadMapTri` is CORA's `quadMap(Z, Q)` of one zonotope, `N` generators `g_1..g_N`, center `g_0 := c`, `Z = [g_0 .. g_N]` (columns), with the generators of CORA's `aux_quadMapSingle` and not the `(N + m + 1)²` of `zonotope.quadMap` (polynomial zonotopes). The result is the same for every dtype; at `nearest` every `Down` and `Up` below is the machine's rounding and the result's `E` is the zero box. Per output `i` (`Q_i` the `n x n` matrix `Q[i]`), in this order (`Zonotope.quadMapTri_outer`):

1. The operand. If `le(sup_k, 0)` and `le(0, inf_k)` for every `k` of `Z`'s `E` (the box is zero; always so for a CORA zonotope), `Z` itself; else `absorbRounding Z` (the `n` generators `diag(errorBound E)` appended, `E := 0`). `N` is its generator count.
2. The entry `M_ab = g_aᵀ Q_i g_b`, `a, b = 0..N`, as `(g_aᵀ Q_i) g_b` like MATLAB's `Zmat' * Q{i} * Zmat`: the row `w_k = dotDown(column k of Q_i, g_a)` (`dotDown(x, y) = sumDown_r mulDown(x_r, y_r)`, summed from the last entry; `dotUp` for the upper bound), then `M_ab = sumDown_k min(mulDown(w↓_k, g_b,k), mulDown(w↑_k, g_b,k))` (summed from the last entry; `max` and `Up` for the upper bound). At `nearest` `w↓ = w↑` and this is the plain dot product.
3. The center `c_i = addDown(M_00, sumDown_s half(M_ss))`, `s = 1..N` (the sum from the last `s`; `half` exact).
4. The generators, `h = N + N(N+1)/2` of them: first `half(M_ss)` for `s = 1..N`; then, for the columns `j = 0..N-1` in this order and in each the rows `r = j+1..N` in this order (the strict lower triangle of `M + Mᵀ` read down its columns, which is `quadMatoffdiag(kInd(:))` of MATLAB), `addDown(M_rj, M_jr)` (the lower entry first). The pairs with `j = 0` are the linear terms `c ᵀQ g_r + g_rᵀ Q c`.
5. The same with `Up` for `c↑` and the generators `G↑`; the result's center and generators are the `Down` ones, and the box is `E = residual(c↓, c↑, c↓) + [-ρ, ρ]`, `ρ_i = sumUp_l subUp(G↑_il, G↓_il)` (`generatorError`; `residual` is `[subDown(c↓, c↓), subUp(c↑, c↓)]`).

CORA's `nonzeroFilter` and, for one nonzero `Q_i`, its single box generator `sum(abs(G), 2)` are exact operations on this zonotope and are applied by the caller. The output order is the one above; a column of zeros is not removed.

### The further classes

Wire shapes (every class carries its error box as `E`, `{"inf","sup"}`, absent means zero; `P`'s
slacks `b_error`, `be_error` absent mean zero):

| class | shape |
|---|---|
| halfspace polytope | `{"A","b","Ae","be","b_error","be_error","E"}`: `A x <= b`, `Ae x = be` |
| vertex polytope | `{"V","E"}`: `V` has one column per vertex |
| constrained zonotope | `{"c","G","P","E"}`, `P` a halfspace polytope on the coefficients; or CORA's `{"c","G","A","b","E"}`, `P` the rows `A xi = b` (the box `[-1,1]^h` is implicit) |
| constrained polynomial zonotope | `{"c","G","GI","Exp","E","A","b","EC","b_error","id"}`: the polynomial part as a polynomial zonotope (`Exp` `p x h`, the identity where absent; `id` the identifiers, `1..p` where absent), the rows `A mu_EC(alpha) = b` on the unit box (`A` `m x q`, `EC` `p x q`; none where `A` is absent), each row within its slack `b_error` |
| ellipsoid | `{"Q","q","E"}` |
| capsule | `{"c","g","r","E"}` |
| zonotope bundle | `{"Zs":[zonotope, ...]}` |
| interval matrix | `{"inf","sup"}`, two matrices |
| matrix zonotope | `{"c","G":[matrix, ...],"E"}`, `E` an interval matrix |
| emptySet, fullspace | `{"n": n}` |
| linear system | `{"A","B","c","C","D","k","E","F"}`, `A` square, the rest optional |

Operands are `cZ`/`cZ2`, `zB`/`zB2`, `P`/`P2`, `E`/`E2`, `C`/`C2`, `IM`/`IM2`, `mZ`/`mZ2`, and `n` for
the two scalar-free classes (`S` their other operand). A polytope is in either form, an op names
the form it takes.

A set result has the operand's key (`cZ1`, `cZ2` for a split). A box is `I`, a zonotope `Z`, a
Boolean or a bound `value`; `contains` and `disjoint` are certified.
Tuning CORA has no argument for is a required field: `k`, `p` (Newton steps, trigonometric steps),
`steps`, `sigma`. Indices are 0-based, a field an op does not list is refused by name.

`conZonotope.` (`Ops/ConZonotopeOps.lean`; result `cZ`):

| op | fields | float definition |
|---|---|---|
| `and`, `convHull`, `plus` | `cZ2` | `ConZonotope.intersection`, `.linComb`, `.plus` |
| `cartProd` | `cZ2` | `ConZonotope.cartProd` |
| `compact` | `method` (`zeros`), `tol` | `ConZonotope.compact` |
| `conIntersect` | `cZ2`, `R` | `ConZonotope.conIntersect` |
| `contains` | `point` (a column), `tol`, `H`, `beta0` | `ConZonotope.containsPoint`; `contains`. The certificate: `H` a right inverse of `G` (`h x n`, default `Zonotope.rightInvCandidate`), `beta0` a coefficient point (`h` entries, default `0`). `true` proves the point inside; a set with an equality row `A xi = b` is always `false` (`ConZonotope.interiorCert` needs `P.me = 0`). A zonotope or box as second operand has no float definition |
| `isFullDim` | `tol`, `H`, `beta0` | `ConZonotope.isFullDim` at the same certificate; `value`, `true` proves an interior point, `false` for an equality row |
| `cubMap`, `quadMap` | `T`, `Q` | `ConZonotope.cubMap`, `.quadMap` |
| `empty`, `origin` | `n` | `ConZonotope.empty`, `.origin` |
| `enclose` | `M`, `cZ2` | `ContSet.enclose` |
| `intersectHPolytope` | `P` | `ConZonotope.intersectHPolytope`, the rows of `P` as constraints on the factors, no new factor; `cZ` |
| `intersectHPolytopeFactors` | `P` | `ConZonotope.intersectHPolytopeFactors` (`intersectHPolytopeFactors_outer`, `_none`), CORA's form. The rows `Ae` go onto the factors first. Row `i` of `A` then becomes the equality `a'G beta + s (lb - b)/2 = (b + lb)/2 - a'c` with a new factor `s`, the generators padded by one zero column per row. `lb` is the checked minimum of `a'(c + G beta)` over the factors after `Ae`, the same set for every row, or that of the box without one. `isEmpty`, `true` only with a proof, else `cZ`. In order: slope `half (lb - b)`; right-hand side `half (b + lb) - a'c`. Fixtures 15714 to 15719 |
| `intersectStrip` | `C`, `phi`, `y`, `Lambda` | `ConZonotope.intersectStrip` |
| `dualBound` | `C` (`p x q`), `d`, `w` (`q`), `lambda` (`p`); no `cZ` | `ConZonotope.dualBound` (`ConZonotope.dualBound_le`; CORA.cpp's dual certificate, `priv_dual_lower`): `h`, a lower bound of `w' beta` over `beta` in `[-1, 1]^q` with `C beta <= d`. In order: `mu = max(lambda, 0)`, then `s_j = w_j + sum_i mu_i C_ij` (the sum nested to the right, rounded up, and again rounded down). The bound at `mu` is `-(sum_j max(abs(s_up_j), abs(s_down_j))) - sum_i mu_i d_i` (sums up, the difference down), and the answer the larger of that and `-(sum_j abs(w_j))`. At `nearest` both roundings agree. The rows of a split and of the ReLU faces are rows of this kind (`ConZonotope.phaseRow_holds`) |
| `fourierMotzkinBounds` | `C` (`p x q`), `d`, and `B` (a box `{"inf","sup"}`, one pass) or `k` (passes from the unit box); no `cZ` | `ConZonotope.fourierMotzkinBounds`, `.fourierMotzkinIter` (new, Koller et al. ICLR 2026, Prop. 3), or with `order` `"cora"` (default `"coralean"`) the same passes with `Interval.contractHalfspaceRowSum`; `I`, the bounds of `C x <= d` in `B`. The first step of `approximateBoundsWithGPU`; the box `c + G beta` of the factor bounds is `conZonotope.intervalTight` |
| `isBounded`, `isequal`, `representsa` (`emptySet`) | `cZ2`, `tol` | constant `true`; `ConZonotope.isequal`, `.representsa_emptySet`; `value` |
| `isIntersecting` | `cZ2`, `tol` | `ConZonotope.isDisjointLP`; `disjoint` |
| `lift`, `project` | `N`, `dims` | `ConZonotope.reindex`, `.project` |
| `mtimes` | `M` | `ConZonotope.mtimes` |
| `reduce` | `order`, `method` (`girard`) | `ConZonotope.reduce` |
| `split` | `dim`, `I` (optional box) | `ConZonotope.split`, or with `I` `ConZonotope.splitWith`: the box `I` (CORA's box of the set from linear programs, which the caller sends) cut by `Interval.splitAt`, the set intersected with each half; `cZ1`, `cZ2`. The halves cover the set when `I` holds it (`ConZonotope.splitWith_outer`) |
| `rescale` | `xiL`, `xiU` (the factor ranges, `h` entries) | `ConZonotope.rescale` at the ranges, which CORA finds by linear programs or Gauss-Jordan elimination and the caller sends; `cZ` |
| `rescaleIter` | `eps` | `ConZonotope.rescaleIterFloat`: factor bounds proven over the original constraints (multipliers of an elimination of `[Ae I]`, one pass), then `rescale`; `cZ`, or `empty` |
| `dim` | | the dimension; `value` |
| `supportFunc` | `dir`, `type` (`upper`), or also `lambda` (one weight per equality row) and `mu` (per inequality row) | `ConZonotope.boundDot`; with weights `ConZonotope.boundDotDual` (`boundDotDual_le`), sound for every weight, no linear program: `d c + (mu b + (l+ b + (l- (-b) + sum_j abs r_j)))` with `r_j = d g_j + (-mu A_j + (-(l+ A_j) + l- A_j))`, every sum from the last term; `value` |
| `vertices` | | `ConZonotope.vPolytopeBox`; `V`, `E` |
| `zonotope`, `interval`, `zonoBundle` | | `ConZonotope.zonotope`, `.interval`, `.zonoBundle`; `Z`, `I`, `zB` |
| `intervalTight` | `k` | `ConZonotope.intervalTight`: the box of `c + G beta + E` with the factors bounded by `k` Fourier-Motzkin passes on the constraint (`conZonotope.fourierMotzkinBounds` in one go, no linear program); `I`. Looser than CORA's `interval`, which solves two programs per coordinate, and tighter than `conZonotope.interval`, which drops the constraints. Pure float arithmetic, so another implementation can match it bit for bit |
| `intervalCert` | `cZ`, optional `y` | `ConZonotope.intervalCertWith`: the box of `c + G beta + E` from dual certificates, the weak-duality bound of the program `max / min e_i'(c + G beta)` over the constraint and the unit box, checked in directed rounding, so outer for every `y`. `y` is an array with one entry per coordinate, each `{"up": W, "lo": W}`, `W = {"y","zu","zl"}` the multipliers of the inequality rows and of the upper and lower halves of the equality rows (column vectors of lengths `m`, `me`, `me`) for the upper end and the lower end; a missing entry or end is the multipliers of the exact simplex at Q (`ConZonotope.intervalCert`). Weights are clamped at 0, the residual `G_i - A'y` is paid by the unit box; all zero is the zonotope's box. An LP solver outside Lean sends its dual solution, and the same `y` gives a bit-identical `I`; `weights` returns the multipliers used |

`conPolyZono.` (`Ops/ConPolyZonoOps.lean`; result `cPZ`, `cPZ1`, `cPZ2` for two halves; a result
carries no identifiers):

| op | fields | float definition |
|---|---|---|
| `enclose` | `cPZ2`, a set with the same exponents and constraints | `ConPolyZono.encloseShared` (`encloseShared_outer`): the segments between the points of both sets at equal factors, one factor more; CORA.cpp's bit for bit at `nearest` |
| `and`, `plus`, `linComb`, `convHull`, `exactPlus` | `cPZ2` | `ConPolyZono.intersection`, `.plus`, `.linComb`, `.convHull`, `.exactPlus` (both sets on the same `p` factors) |
| `cartProd` | `cPZ2` (any dimension) | `ConPolyZono.cartProd` |
| `mtimes` | `M` | `ConPolyZono.mtimes` |
| `project`, `lift` | `dims`; `N`, `dims` | `ConPolyZono.project`, `.reindex` |
| `compact` | `method` (`all`), `tol` | `ConPolyZono.compact` (the generators, the rows, the factors no block reads) |
| `reduce` | `order`, `method` (`girard`) | `ConPolyZono.reduce` (`compact`, then `reduceGirard`) |
| `split` | `dim`, `I` (optional box, default `ConPolyZono.interval`) | `ConPolyZono.splitWith`: the box cut by `Interval.splitAt`, each half `Interval.zonotope` then `Zonotope.conPolyZono` (CORA's `conPolyZono(I)`), intersected with the set; `cPZ1`, `cPZ2`. Outer when `I` holds the set (`splitWith_outer`) |
| `splitDepFactor`, `getSubset` | `factor` (an identifier); `cen`, `rad` | `ConPolyZono.splitDepFactor`; `.getSubset`, the factor as `cen + rad alpha` in both blocks, the binomial terms unmerged |
| `splitLongestGen` | | `ConPolyZono.splitLongestGen` (`longestFactor`; the set twice when there is no factor) |
| `isequal`, `representsa` (`point`) | `cPZ2`, `tol` (`0`) | `ConPolyZono.isequal`, `.representsa_point`; `value` |
| `isBounded` | | constant `true`: the set is compact (`ConPolyZono.isCompact_toSet`); `value`; fixtures 19327, at `nearest` 19351 |
| `dim`, `center` | | the dimension, `ConPolyZono.center`; `value`, `c` |
| `polyZonotope`, `zonotope`, `interval` | | `ConPolyZono.polyZonotope` (the constraints dropped), `.zonotope` (both blocks, nothing halved), `.interval`; `P`, `Z`, `I` |
| `origin`, `empty` | `n` | `ConPolyZono.origin`, `.empty` (the row `0 = 1`) |
| `ofZonotope`, `ofPolyZonotope`, `ofConZonotope` | `Z`; `P`; `cZ` | `Zonotope.conPolyZono` (identity exponents), `PolyZonotope.conPolyZono` (no rows), `ConZonotope.conPolyZono` (the rows `A xi = b`, inequalities held to their enclosure) |
| `quadMap` | `Q` (an array of `n x n` matrices, at least one) | `ConPolyZono.quadMapCora`, CORA.cpp's `quad_map`: `PolyZonotope.quadMapCora` of the polynomial part (as `polyZonotope.quadMap`), the rows kept on the same factors, the zero generators dropped (a merged column that sums to zero too, as CORA.cpp's constructor); `cPZ`. Every dtype (`ConPolyZono.quadMapCora_outer`, `dropZeroGens_outer`) |
| `rescale` | `D` (`{"inf","sup"}`, one interval per identifier, in the order of `id`; may be left out without rows) | `ConPolyZono.rescaleCora`, CORA.cpp's `rescale` after its contraction: the domain `D` is the contractor's (`priv_contract_poly`), which the caller sends. Every factor still in the set whose interval is not `[-1, 1]` becomes `cen + rad alpha` (`getSubset`, `cen = (hi + lo) 0.5`, `rad = (hi - lo) 0.5`), then `compact`, factor after factor; `cPZ` with `id`, the identifiers of the factors kept. Without rows the set as it is. `nearest` only: the result holds the set only when `D` holds every factor value the rows allow |

`zonoBundle.` (`Ops/ZonoBundleOps.lean`; result `zB`):

| op | fields | float definition |
|---|---|---|
| `and`, `convHull`, `plus`, `cartProd` | `zB2` | `ZonoBundle.intersection`, `.linComb`, `.plus`, `.cartProd` |
| `conZonotope` | | `ZonoBundle.conZonotopeAll`; `cZ` |
| `conPolyZono` | | `ZonoBundle.conPolyZonoAll` (`conPolyZonoAll_contains`); `cPZ` |
| `empty`, `origin` | `n` (`empty`: `n > 0`) | `ZonoBundle.empty`, `.origin` |
| `enclose` | `M`, `zB2` | `ContSet.enclose` |
| `enlarge` | `factor` | `ZonoBundle.enlarge` |
| `interval` | | `ZonoBundle.intervalAll`; `I` |
| `isBounded`, `isequal`, `representsa` (`emptySet`) | `zB2`, `tol` | constant `true`; `ZonoBundle.isequal`, `.representsa_emptySet`; `value` |
| `isIntersecting` | `zB2`, `tol` | `IsDisjoint` (`isDisjointZonoBundleZonoBundle`); `disjoint` |
| `isIntersectingExact` | `zB2`, `tol` | `ZonoBundle.disjointExact` of the intersection (`disjointExact_intersection`): the program of a common point, `x - G_i b_i - e_i = c_i` per member, proved empty by the exact certificate check; `disjoint`, `true` only with that proof |
| `lift`, `project` | `N`, `dims` | `ZonoBundle.reindex`, `.project` |
| `mtimes`, `quadMap` | `M`, `Q` | `ZonoBundle.mtimes`, `.quadMap` |
| `encloseCora` | `zB2` (as many members as `zB`) | `ZonoBundle.encloseCora` (`encloseCora_outer`): member `i` is `Zonotope.linComb` of member `i` of each, CORA's `enclose` |
| `polytope` | `p` | `ZonoBundle.hPolytopeAll`; `P` |
| `reduce` | `order`, `method` (`girard`) | `ZonoBundle.reduce` |
| `reduceCombined` | `method` (`methC`) | `ZonoBundle.reduceCombined`; `Z` |
| `replace` | `index`, `Z` | `ZonoBundle.replace` |
| `split` | `Lambda` (`n x n`, the edge directions), `B` (a box in the transformed coordinates), `dim` | `ZonoBundle.split`; `zB1`, `zB2` (the float definition takes `Lambda` and `B` as arguments, it does not compute CORA's `box(Lambda^-1 Z)`) |
| `shrink` | | `ZonoBundle.shrink` |
| `supportFunc` | `dir`, `type` (`upper`), or also `lambda` | `ZonoBundle.boundDotLP`; with `lambda` `ZonoBundle.boundDotDual` (`boundDotDual_le`), the bound above for the bundle's constrained zonotope, `n` rows `G_1 xi_1 - G_i xi_i = c_i - c_1` per further member; `value` |
| `zonotope` | | `ZonoBundle.zonotope` at `minVolIdx`; `Z` |

`probZonotope.` (`Ops/ProbZonotopeOps.lean`; operand `P`, `P2`, each `{"Z", "cov"}`: the zonotope of
the means and the covariance, an interval matrix `{"inf","sup"}` or a matrix, its point; a set result
is `Z` and `cov`, the covariance as an interval matrix). Every op is served at every dtype:

| op | fields | float definition |
|---|---|---|
| `probZonotope` | `Z`, `g` (`n x q`, one generator per column), no `P` | `ProbZonotope.ofGenerators`: `Z` and `g g'` |
| `plus` | `P2` | `ProbZonotope.plus`: `Z + Z2` and `cov + cov2` |
| `mtimes` | `M` (`m x n`) | `ProbZonotope.mtimes`: `M Z` and `(M cov) M'` |
| `abs`, `project`, `reduce` | `dims`, `order` | `ProbZonotope.abs`, `.project`, `.reduceGirard`; the covariance kept or its submatrix |
| `mean`, `sigma` | | the fields; `Z`, `cov` |
| `representsa` | `type` (`emptySet`), `tol` | `ProbZonotope.representsaEmptySet`; `value` |
| `vertices`, `polytope` | | the corners of the means (`ProbZonotope.mean`): `Zonotope.polygon` in the plane, else `ProbZonotope.vPolytope` (`2^20` corners at most); `V`, `E` |
| `zonotope`, `interval`, `sup` | `m`, `p` (Newton steps) | `ProbZonotope.zonotope`, `.interval`, `.sup`: the means plus the box of radius `m sqrt(n cov_ii)`; `Z`, `I`, `value` |
| `max` | `m`, `p`, `k` | `ProbZonotope.max` (Gershgorin's bound of the least eigenvalue); `value`, `null` where no bound is found |

`probZonotope`, `plus`, `mtimes`, `abs`, `project`, `reduce`, `mean`, `sigma` and `representsa` are
CORA.cpp's `ProbZonotope` bit for bit at `nearest` (its `Sigma` as `cov`, `g` the transpose of its
rows): the products sum from the last term as its `lean` backend does (fixtures 10800-10841, and 1800
random cases). `zonotope`, `interval`, `sup`, `max`, `vertices` and `polytope` are outer bounds and
not CORA.cpp's computation: CORA.cpp's confidence set takes the eigenvectors of `Sigma` (`eigh`,
Eigen's iteration) and its peak density their product, so its answer lies in the reply at `binary64`
(350 random cases per op), not bit for bit. Not served: `generators` and `pyramid` (`eigh`), and `enclose`:
CORA.cpp maps the confidence set by `expm` (Eigen's Pade solve), CORALean's float `enclose` maps the
means alone, so the two neither agree nor nest.

`polytope.` (`Ops/PolytopeOps.lean`; halfspace form unless said):

| op | fields | float definition |
|---|---|---|
| `Inf`, `empty`, `origin` | `n` | `HPolytope.fullspace`, `.emptySet`, `.origin` |
| `and` | `P2` (both forms) | `HPolytope.intersection`, `VPolytope.intersection` |
| `cartProd` | `P2` | `HPolytope.cartProd` |
| `compact` | `method` (`zeros`, `aligned`, `AtoAe`), `dom` (a box the rounding of the rows is paid over), `p` (Newton steps), `tol` | `HPolytope.compactZeros`, `.compactAlignedIneq`, `.compactAtoAe`; `redundant` needs a linear program |
| `contains`, `isIntersecting` | `I` or `Z` (`isIntersecting` also `zB` or a second polytope `P2`), `tol` | `Contains`, `IsDisjoint` (`containsPolytopeInterval`, `...Zonotope`, `isDisjointPolytopeZonoBundle`); for `P2` a Farkas certificate checked in ℚ, `HPolytope.isDisjointHPolytope` (`isDisjointHPolytope_sound`, fixtures 18720-18726), replies `contains`, `disjoint` |
| `isIntersectingExact` | `Z` or `cZ`, `threshold` (default the double `1e-6`) | `ConZonotope.isDisjointHPolytopeLP` (`isDisjointHPolytopeLP_sound`): CORA.cpp's program of a common point, `min t` with `A x - t <= b`, `Ae x = be`, `x = c + G z`, `z` in the unit box and the set's own constraints, its answer checked exactly. `value` is `false`, a proof that the sets share no point, if the program is proved empty or `t` proved at least `threshold`; `lower` the proved bound of `t` or `null` (`excessHPolytope_sound`), `empty`. Slacks and error boxes are refused. The unit box is the solver's bounds at `nearest`, rows at the other dtypes; fixtures 15923-15925 |
| `isequal` | `P2`, `tol` | `HPolytope.isequal` (halfspace form only; `VPolytope` has no float `isequal`, a vertex operand is refused) |
| `not` | `eps` | `HPolytope.not`; `P`, only for a polytope of one inequality and no equality (the other cases are an error) |
| `normalizeConstraints` | `dom`, `type` (`b`) | `HPolytope.normalizeConstraints`; `P` |
| `normalizeConstraintsCora` | `dom`, `type` (`b`) | `HPolytope.normalizeConstraintsCora` (`normalizeConstraintsCora_outer`): rows divided, an equality by its offset, CORA.cpp's order; `P` |
| `reduceOverDomain` | `dom`, `p` (Newton steps), `type` (`outer`, `inner`) | `HPolytope.reduceOverDomain`; `P` |
| `minkDiff` | `I` (a box) or `Z` (a zonotope), the subtrahend | `HPolytope.minkDiffOf` with `Interval.boundDot`, `Zonotope.boundDot` as the row certificates; `P` |
| `lift`, `projectHighDim` | `N`, `dims` (`projectHighDim`: both forms) | `HPolytope.lift_`, `.projectHighDim`, `VPolytope.projectHighDim` |
| `minus` | `v` | `HPolytope.minus` |
| `representsa` | `type` (`fullspace` or `conHyperplane`), `tol` | `HPolytope.representsaFullspace`, `HPolytope.representsaConHyperplane` (`representsaConHyperplane_sound`: `true` for one nonzero equality row, or for two opposite inequality rows and no equality; exact, no tolerance); `value` |
| `box`, `interval` (vertex form) | | `VPolytope.interval`; `I` |
| `center` (vertex form) | | `VPolytope.centerBox`; `I` |
| `convHull`, `or`, `plus` (vertex form) | `P2` | `VPolytope.convHull`, `.plus` |
| `enclosePoints` | `points`, `method` (`outer`) | `VPolytope.enclosePoints` |
| `isBounded`, `isFullDim` (vertex form) | `tol` | constant `true`; `VPolytope.isFullDim`; `value`. `isBounded` is `true` for every vertex polytope the oracle can read: the convex hull of finitely many vertices is bounded, the empty one included, and `inf`/`nan` coordinates are refused on input |
| `mtimes`, `project` (vertex form) | `M`, `dims` | `VPolytope.mtimes`, `.project` |
| `supportFunc` (vertex form) | `dir`, `type` (`upper`) | `VPolytope.boundDot`; `value` |
| `conZonotope`, `zonotope`, `zonoBundle`, `ellipsoid` (vertex form) | `sigma` for `ellipsoid` | `VPolytope.conZonotope`, `.zonotope`, `.zonoBundle`, `.ellipsoid`; `cZ`, `Z`, `zB`, `E`. `ellipsoid` is not CORA's covariance or minimum-volume method: it is the bounding box of the hull as a zonotope, enclosed by `Zonotope.ellipsoid` with the scaling `sigma` |

`polygon.` (`Ops/PolygonOps.lean`; operands `pgon`, `pgon2`, `{"pieces":[{"V","E"}, ...]}`, the union of
convex vertex polytopes of the plane; result `pgon`):

| op | fields | float definition |
|---|---|---|
| `contains` | `point`, `tol` | `Polygon.containsPoint` (a vertex triangle of some piece, of three distinct corners, holds the point); `value` |
| `convHull`, `polytope` | | `Polygon.convHull`, the pieces' vertex lists joined; `P` (vertex form) |
| `empty` | | `Polygon.empty`, no piece |
| `interval` | | `Polygon.interval`; `I` |
| `isBounded`, `isConvex`, `isFullDim` | | constant `true`; `Polygon.isConvex`, `.isFullDim` (sufficient only); `value` |
| `isIntersecting` | `pgon2`, `tol` | `Polygon.isDisjoint` (a separating edge normal for every pair of pieces); `disjoint` |
| `isequal`, `representsa` (`emptySet`) | `pgon2`, `tol` | `Polygon.isequalPieces` (sufficient only), `.representsaEmptySet`; `value` |
| `linComb`, `or`, `plus` | `pgon2` | `Polygon.linComb`, `.or`, `.plus` (every pair of pieces) |
| `minus`, `mtimes`, `times` | `point`, `M` (`2 x 2`), `factor` | `Polygon.minus`, `.mtimes`, `.times` |
| `project` | `dims` (two indices) | `Polygon.project` |
| `provedPoints` | `points` | `Polygon.pointsCertified`; `P`: the points, `null` unless a triangle of a piece holds each |
| `splitIntoConvexSets` | | `Polygon.splitIntoConvexSets`, the stored pieces; `pieces` |
| `getRegions` | | `Polygon.getRegions`, the pieces grouped into regions that no two meet; `regions` (each `{"pgon": …}`) |
| `hausdorffDist` | `pgon2`, `tol`, `fuel` | `Polygon.hausdorffDist`, an upper bound; `value` (`null` where one polygon alone has no piece) |
| `supportFunc` | `dir`, `type` (`upper`) | `Polygon.boundDot` (a polygon without a piece is refused, CORA's `-Inf`); `value` |
| `vertices` | | `Polygon.vertices`, the pieces' vertices in order; `V` |

`ellipsoid.` (`Ops/EllipsoidOps.lean`; result `E`):

| op | fields | float definition |
|---|---|---|
| `cartProd` | `v` (a point), or `E2` with `s1`, `s2` (default `boxRadius k`), `k`, `sigma` (`n + m <= sigma^2`) | `Ellipsoid.cartProdVec`; `Ellipsoid.cartProd` (the ellipsoid of the product of the boxes) |
| `and` | `point`, `w` (default `Zonotope.basisInverse Q (point - q)`), `a` (default `point - q`), `s` (default `sqrtUp k (a' Q a)`), `k` | `Ellipsoid.andPoint`; `empty` (true: certified outside), `E` (the point as an ellipsoid, else) |
| `contains` | `point`, `w` (as in `and`), `tol` | `Ellipsoid.containsPoint`; `contains`, `true` proves the point inside |
| `ellipsoidNorm` | `point`, `w` (default `Zonotope.basisInverse Q point`), `k` | `Ellipsoid.ellipsoidNormUb`; `value`, `null` if `Q w = point` fails exactly |
| `enclosePoints` | `points` (one per column), `T`, `U` (the rotations CORA's `cov` computes, `n x n`), `k`, `method` (`cov`) | `Ellipsoid.enclosePointsCov` |
| `interval` | `s` (default `Ellipsoid.boxRadius k`), `k` | `Ellipsoid.interval`; `I` |
| `intersectStrip` | `method` (`Gollamudi`, `Liu2016`), `c` (a row as a column), `phi` (Gollamudi) or `V` (Liu2016), `y`, `lam`, `k` | `Ellipsoid.intersectStripGollamudi`, `.intersectStripLiu` |
| `isBadDir` | `E2`, `dir`, `mu` (the bound on the generalised eigenvalue) | `Ellipsoid.isGoodDir`; `good`, `true` proves the direction is not bad, `false` says nothing |
| `isBounded` | `tol` | constant `true`; `value` |
| `construct` | | the ellipsoid read and printed back; `E` |
| `center`, `isFullDim` | | `Ellipsoid.center`, `.isFullDim`; `value` |
| `isBigger`, `isequal` | `E2`, `tol` | `Ellipsoid.isBigger`, `.isequal`; `value` |
| `representsa` | `type` (`point`, `origin`), `tol` | `Ellipsoid.representsa_point`, `.representsa_origin`; `value` |
| `lift`, `project` | `N`, `dims` | `Ellipsoid.reindex`, `.project` |
| `mtimes` | `M` | `Ellipsoid.mtimes` |
| `reduce` | `order`, `method` (`girard`) | `Reduce.reduce`: CORA's `reduce` has an empty body, the ellipsoid stays itself; `E` |
| `norm`, `radius` | `k` (`radius`: `p`), `type` (2) | `Ellipsoid.normUb`, `.radius`; `value`. `p` of `radius` is the number of Newton steps of the square roots, not CORA's index of the semi-axis: the result is an upper bound of CORA's largest radius (`sqrt(max(eig(Q)))`), the Euclidean ball about the center that contains `E`. CORALean has no float definition of the `i`-th semi-axis (it needs an eigendecomposition), so CORA's `radius(E, i)` is not served |
| `origin` | `n` | `Ellipsoid.origin` |
| `dim`, `isnan` | | the dimension; whether an entry is NaN (`noNaN`), CORA's constant `false` on finite entries; `value` |
| `plus` | `E2`, `beta` (positive) | `Ellipsoid.plusHalder` (`plusHalder_outer`): a point shifts, in one dimension the radii add, otherwise the shape `(1 + 1/beta) Q1 + (1 + beta) Q2`; `beta` is the fixed point CORA.cpp's loop finds; `E` |
| `minkDiff` | `point` | `Ellipsoid.minkDiffPoint`, `q - p` rounded down and its residual in the box; `E`. The difference of two ellipsoids is not served |
| `supportFunc` | `dir`, `k`, `type` (`upper`) | `Ellipsoid.supportFuncUp`: `d'q` (`dotUp`) plus `sqrtUp k (max(0, quadUp d))` plus the error box's bound, added upward; `value` (`Ellipsoid.supportFuncUp_le`). At `nearest` CORA's `d'q + sqrt(d'(Q d))` bit for bit |
| `vertices` | `k`, one dimension | `Ellipsoid.vertices`; `V` |
| `zonotope` | | `Ellipsoid.zonotope`; `Z` |
| `conPolyZono` | none | `Ellipsoid.conPolyZono` (`conPolyZono_contains`): the columns of a Cholesky factor from above that `isOuterFactor` certifies, else the ellipsoid's box; CORA.cpp's bit for bit at `nearest`; `cPZ` (no identifiers) |
| `polyZonotope` | `U` (`n x n`), `s` (column): CORA.cpp's `svd` of `Q` | `Ellipsoid.polyZonotopeCora`, CORA.cpp's conversion in its order, the generator columns `U diag(sqrt(s))` (`nearest` only); `P` (identifiers `1..n`) |

`capsule.` (`Ops/CapsuleOps.lean`; result `C`):

| op | fields | float definition |
|---|---|---|
| `center`, `isFullDim`, `isequal` | `C2`, `tol` | `Capsule.center`, `.isFullDim`, `.isequal`; `value` |
| `contains` | `point`, `tol` | `Capsule.containsPoint`; `contains` |
| `convHull`, `plus` | `C2`, `k` | `Capsule.convHull`, `.plus` |
| `mtimes` | `M`, `k` | `Capsule.mtimes` |
| `enclose` | `M`, `C2`, `k` | `Capsule.enclose` |
| `enclosePoints` | `points`, `k` | `Capsule.enclosePoints` |
| `empty`, `origin` | `n` | `Capsule.empty`, `.origin` |
| `isBounded` | `tol` | constant `true`; `value` |
| `isIntersecting` | `C2`, `k`, `tol` | `Capsule.isDisjoint`; `disjoint` |
| `lift`, `project` | `N`, `dims` | `Capsule.reindex`, `.project` |
| `radius` | `k` | `Capsule.radius`; `value` |
| `reduce` | `order` | `Capsule.reduce` |
| `representsa` | `type` (`point`, `origin`), `tol` | `Capsule.representsa_point`, `.representsa_origin`; `value` |
| `supportFunc` | `dir`, `type` (`upper`), `p` | `Capsule.boundDotUp`; `value` |
| `volume` | `p`, `k` | `Capsule.volume`; `value` |
| `vertices` | `p`, `k`, planar | `Capsule.vertices`; `boxes`, slow (1001 sampled points) |
| `interval`, `zonotope` | | `Capsule.interval`, `.zonotope`; `I`, `Z` |
| `polytope`, `ellipsoid` | `p`, `sigma` | `Capsule.hPolytope`, `.ellipsoid`; `P`, `E` |

`emptySet.` and `fullspace.` (`Ops/EmptySetOps.lean`, `Ops/FullspaceOps.lean`) hold no scalar, take
the field `n` and call the exact-layer definitions. A set result is `E` or `F`, `{"n": n}`.

| op | fields | definition |
|---|---|---|
| `and`, `convHull`, `plus`, `contains`, `isIntersecting`, `isequal` | `S` (the other operand), `tol` | `EmptySet.and_`, `Fullspace.and_`, `.convHull`, `Plus`, `Contains`, `IsDisjoint`, `.isequal` |
| `center`, `isBounded`, `isFullDim`, `radius`, `volume` | | `EmptySet.center`, `.isBounded`, `.isFullDimTest`, `.radius`, `.volume`, and the `Fullspace` ones |
| `lift`, `projectHighDim`, `project` | `N`, `dims` | `EmptySet.lift_`, `.projectHighDim_`, `.project`, and the `Fullspace` ones |
| `mtimes` | `M` (`m x n`) | the `Mtimes (Mat 𝕋)` instances of `EmptySet`, `Fullspace`; `E` or `F`, `{"n": m}`: the whole space for `fullspace`, whatever the rank (CORA's answer is an interval for a matrix with a zero row) |
| `supportFunc` | `dir`, `type` (`upper`) | `EmptySet.supportFunc` (`-inf`), `Fullspace.supportFunc` (`inf`, `0` at the zero direction); `value` |
| `representsa` | `type` (`emptySet`, `point`, `origin`, `fullspace`), `tol` | the answers the exact layer proves: `emptySet.representsa` is `true` for `emptySet` and `false` for the others (`EmptySet.toSet_ne_singleton`, `.toSet_ne_univ`); `fullspace.representsa` is `true` for `fullspace` and `false` for the others (`Fullspace.toSet_ne_empty`, `.toSet_ne_singleton`, which needs `n > 0`, `n = 0` is refused); `value` |
| `vertices` (`fullspace`) | `n` (1 to 20) | `Fullspace.vertices`: `V` has one column per corner of `[-inf, inf]^n`, column `l` has `inf` in row `j` where `signEquiv n l j`, else `-inf` |
| `Inf`, `empty`, `not` | `n` | `Fullspace.Inf`, `EmptySet.empty`, `.not`, `Fullspace.not` |
| `interval`, `polytope` | | `Interval.empty`, `Interval.Inf`, `HPolytope.emptySet`, `HPolytope.fullspace` |
| `vertices` (`emptySet`) | | `EmptySet.vertices`; `V` |
| `box`, `enclosePoints` (`fullspace`) | `points` | `Fullspace.box`, `.enclosePoints` |

`intervalMatrix.` (`Ops/IntervalMatrixOps.lean`; operand `IM`, result `IM`):

| op | fields | float definition |
|---|---|---|
| `abs`, `rad`, `infimum`, `supremum` | | `Interval.magnitudeMat`, `.radiusMat`, `.infimum`, `.supremum`; `value` |
| `center` | | `Interval.centerBoxMat` |
| `contains` | `M`, `tol` | `Interval.containsMat`; `contains` |
| `dependentTerms` | `r` | `MatExp.dependentTerms`; `intSq`, `intH` |
| `exactSquare` | | `Interval.exactSquare` |
| `mpower` | `exponent` | `Interval.matPow` |
| `plus`, `mtimes` | `IM2` | `Interval.matPlus`, `.matMul` |
| `powers` | `IM2`, `k` | `Interval.powers` |
| `infNorm`, `volume` | | `Interval.infNorm`, `.matVolume`; `value` |
| `norm` | `type` (`1`, `inf`, `fro`), `steps` | `Interval.matNorm`; `value` |
| `expmInd` | `maxOrder` (square `IM`) | `MatExp.expIntervalEnclosure`; `IM`. The norm-bound remainder `expRemainderBound`, coarser than CORA's `exponentialRemainder` |
| `matZonotope` | | `Zonotope.ofIntervalMat`; `mZ` |
| `representsa` | `type` (`emptySet`, `point`, `origin`), `tol` | `Interval.representsa_*` of the vectorisation; `value` |
| `vertices` | | `Interval.matPolytope`, at most 2^20; `V` a list of matrices, `E` |

`matZonotope.` (`Ops/MatZonotopeOps.lean`; operand `mZ`, result `mZ`):

| op | fields | float definition |
|---|---|---|
| `center` | | the stored center; `value` |
| `expm`, `expmInd` | `maxOrder` (square `mZ`) | `MatExp.expMatZonoEnclosure`; `mZ`. As `intervalMatrix.expmInd`: the remainder is the norm-bound box |
| `expmOneParamSeries` | `C`, `G`, `r`, `order`, `rp`, `fk`, and `c`, `g` (columns) for an input | `MatExp.expmOneParamSeriesFloat`, CORA.cpp's `expm_one_param` in its order (the powers `r^k` and weights `r^k/k!` are inputs, `nearest` only); `enclosure`, `powers` (each `c`, `G` of `M`), `remainder` (`null` without halvings), `input` |
| `intervalMatrix` | | `Zonotope.matInterval`; `IM` |
| `mpower` | `exponent` | `Zonotope.mpower` |
| `mtimes`, `plus` | `mZ2` | `Zonotope.matMul`, `.matPlus` |
| `powers` | `mZ2`, `k` | `Zonotope.powers` |
| `transpose` | | `Zonotope.transpose` |
| `norm` | `type`, `steps` | `Zonotope.matNorm`; `value` |
| `representsa` | `type` (`point`, `origin`), `tol` | `Zonotope.representsa_*` of the vectorisation; `value` |
| `vertices` | | `Zonotope.matPolytope`, at most 2^20 generators; `V`, `E` |
| `zonotope` | | `Zonotope.vec`; `Z` |

`matPolytope.` (`Ops/MatPolytopeOps.lean`; operand `mP`, `{"V": [matrix, ...]}` with an optional
error box `E`, result `mP`; fixtures 19300-19308, at `nearest` 19330-19336):

| op | fields | float definition |
|---|---|---|
| `mtimes` | `mP2` | `VPolytope.matMul` (`matMul_outer`): every vertex of `mP` times every one of `mP2`, the latter fastest |
| `mpower` | `exponent` (square `mP`) | `VPolytope.mpower` (`mpower_outer`): the identity, the set, or the product with the set from the right |
| `polytope` | | `VPolytope.vec` (`vec_exact`), the columns of every vertex stacked; `P` with `V` |
| `ofPolytope` | `P` (with `V`) for `mP` | `VPolytope.matPolytope` (`matPolytope_exact`), every vertex as a column: CORA's `polytope/matPolytope` |

`spectraShadow.` (`Ops/SpectraShadowOps.lean`; a shadow is `{"A0", "A": [matrix, ...], "c", "G"}`, one
matrix and one column of `G` per variable, result `S`; fixtures 29001-29019, both oracles):

| op | fields | float definition |
|---|---|---|
| `plus`, `cartProd` | `S`, `S2` | `SpectraShadow.plus` (`plus_outer`), `SpectraShadow.cartProd` (`cartProd_outer`) |
| `and` | `S`, `S2` | `SpectraShadow.inter` (`inter_outer`) |
| `convHull`, `or` | `S`, `S2` | `SpectraShadow.convHull_` (`convHull_outer`), `SpectraShadow.or` |
| `enclose` | `S`, `M`, `S2` | `ContSet.enclose` (`enclose_outer`) |
| `mtimes`, `project` | `S`, `M` or `dims` | `SpectraShadow.mtimes` (`mtimes_outer`), `SpectraShadow.project` (`project_outer`) |
| `empty`, `inf` | `n` | `SpectraShadow.empty` (`empty_exact`), `SpectraShadow.Inf` (`Inf_exact`) |
| `generateESumRep` | `S` | `SpectraShadow.generateESumRep`; reply `B0`, `B`, `C` |
| `ofZonotope`, `ofInterval`, `ofConZonotope`, `ofPolytope`, `ofEllipsoid`, `ofCapsule`, `ofZonoBundle` | `Z`, `I`, `cZ`, `P`, `E`, `C`, `zB` | CORA's `spectraShadow(set)`: the conversions of `ContSet/Conversion/Float` |

`partition.` (`Ops/PartitionOps.lean`; fixtures 19310-19320, at `nearest` 19340-19347). The operand
`dividers` holds one column of at least two increasing numbers per dimension. Cells and segments
count from 1, as in CORA:

| op | fields | float definition |
|---|---|---|
| `nrOfCells` | | `GridPartition.nrOfCells`; `value` |
| `cellSegments` | `cells` | `GridPartition.cellSegments`; `segments`, a row per cell |
| `cellIndices` | `segments` | `GridPartition.cellIndices`; `cells`, 0 for a row out of range |
| `cellIntervals`, `cellPolytopes`, `cellZonotopes` | `cells` (all without it) | `GridPartition.cellIntervals`, `.cellPolytopes`, `.cellZonotopes`; `Is`, `Ps`, `Zs`; a number that is no cell is left out |
| `cellCenter` | `cells` (all without it) | `GridPartition.cellCenter` (`cellCenter_mem`); `Is`, a box around each center (its two ends equal at `nearest`), empty if a number is no cell |

`linearSys.` (`Ops/LinearSysOps.lean`; the system's fields `A`, `B`, `c`, `C`, `D`, `k`, `E`, `F`
at the top level of the request; `timeStep`, `taylorTerms`, `zonotopeOrder` CORA's names):

| op | fields besides the system | float definition |
|---|---|---|
| `reach` | `X0`, `U`, `tStart`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `linAlg` (`standard`, `wrapping-free`) | `LinearSys.reachFloat`, `.reachWrappingFreeFloat`, with `U` or `c != 0` `.reachFloatInput`, `.reachWrappingFreeFloatInput`; `timePoint` (not wrapping-free), `timeInterval`: arrays of zonotopes; `tFinal` rounded up to a whole number of steps from `tStart` (`Reach.horizon`) |
| `canonicalForm` | `U`, `uVec`, `W`, `V`, `vVec` | `LinearSys.canonicalFormFloat`; `sys`, `U`, `u` (box), `V`, `v` (box) |
| `isCanonicalForm` | | `LinearSys.isCanonicalFormFloat`; `value` |
| `outputSet` | `R`, `U`, `V` (noise, optional) | `OutputEq.outputSet`, `.outputSetNoise` at `Zonotope`; `Z` |
| `taylorMatrices` | `timeStep`, `taylorTerms` | `LinearSys.expIntervalFloat`, `MatExp.intervalCorrectionMatrix`; `eAdt`, `F`. CORA's entrywise matrices at the admissible order `ηe` of `oneStepClosedForm` (`MatExp.expRemainderEntrywise` at `ηe + 8`, `intervalCorrectionMatrixEntrywise`, `intervalConstCorrectionMatrixEntrywise`): `order` (`ηe`), `W`, `FEntrywise`, `GEntrywise`, all `null` when no order below `taylorTerms + 4096` admits the enclosure of `e^{\|A\|Δt}`. CORA's matrices at `taylorTerms` itself (`LinearSys.taylorMatricesFloat`: `e^{\|A\|Δt}` by scaling and squaring, `expRemainderSquaringFloat`): `WCora`, `FCora`, `GCora`, all `null` when no count of halvings below `128` brings `\|A\|Δt` to norm `1/2` |
| `oneStep` | `X`, `U`, `u`, `timeStep`, `taylorTerms` | `LinearSys.oneStepMoved` (`oneStepMoved_outer`): the center of `U` joins `u`, then `LinearSys.oneStepFloat`; `timePoint`, `timeInterval`. Refused for a step that is not positive, fewer than 2 terms, an order that is not admissible (`LinearSys.IsOrderAdmissibleFloat`), and a set `U` whose error box leaves 0 out; fixture 15890 |
| `oneStepClosedForm` | `X`, `U`, `u`, `timeStep`, `taylorTerms` | `LinearSys.oneStepClosedFormFloat`, CORA's closed form (below); `timePoint`, `timeInterval`, both `null` when no order below `taylorTerms + 4096` admits the enclosure of `e^{\|A\|Δt}`, or no `s < 128` has `‖AΔt‖ / 2^s ≤ 1/2` |
| `homogeneousSolution` | `X`, `timeStep`, `taylorTerms` | `LinearSys.timePointStepFloat`; `Z` |
| `post` | `X`, `timeStep`, `taylorTerms` | `LinearSys.timePointStepFloat`, `.timeIntervalFloat`; `timePoint`, `timeInterval` |
| `initReach` | `Rtau`, `timeStep`, `taylorTerms`, `step` | `LinearSys.reachStepkWrappingFreeFloat`; `Z` or `null` |
| `affineSolution`, `particularSolution_constant`, `particularSolution_timeVarying` | `V`, `r`, `taylorTerms` | `LinearSys.inputSolutionFloat`; `Z` |
| `errorSolution_adaptive` | `Vdyn`, `Vstat` (optional), `timeStep`, `taylorTerms` | `LinearSys.errorSolutionAdaptiveFloat`; `Z` |
| `reachKrylov` | none of the system's: `C`, `R0`, `RV`, `vectors` (per vector of `R0`, null for zero: windows `{V, H, norm, F, error, steps}`), `inputSpaces` (`{V, H, norm, bound}`, null for zero), `constant` (`{proj, H, V, G, bound, active}`), `times`, `timeStep`, `zonotopeOrder`, `expm` (`{M, E}`: the exponentials CORA.cpp took, matched by `M`'s exact text), `U` and `B` (optional) | `LinearSys.reachKrylovFloat`, the steps of CORA.cpp's `alg::Krylov`; `steps` (`timePoint`, `timeInterval`), with `U` also `V` (`B ⟨0, G_U⟩`) and `uTrans` (`B c_U`); `nearest` only |
| `reachAdaptiveSound` | `A`, `B`, `C` (optional; none: no input, the identity), `x0`, `G0`, `uc`, `GU` (with `B`), `P`, `L`, `a`, `growth` (optional certificate of `A`; `growth` `0` if absent), `curvature` (optional, below), `tFinal`, `error`, `levels` (the finest step is `tFinal / 2^levels`), `skip` (optional, `[[from, to], …]` in cells `tFinal / 2^levels`: no sets needed), `maxTrials` | `LinearSys.reachAdaptiveSoundFloat`, proved an enclosure at every sound dtype (`LinearSys.reachAdaptiveSoundFloat_outer`), every dtype. Returns `steps`, each `start`, `width` (in cells), `timeStep`, `budget`, `error`, `errorEnd` and the sets `timeInterval`, `timePoint` of `C x` (`c`, `G` a list of generators, `r` a box; `null` where skipped) |
| `reachStandardSound` | `A`, `B`, `C`, `x0`, `G0`, `uc`, `GU`, `P`, `L`, `a`, `growth`, `curvature` as `reachAdaptiveSound`, `timeStep`, `steps`, `zonotopeOrder` (of the varying input's solution) | `LinearSys.reachStandardSoundFloat`, proved an enclosure at every sound dtype (`LinearSys.reachStandardSoundFloat_outer`), every dtype; a step whose series are refused takes its enclosures from substeps. Returns `steps`, each with the sets `timeInterval` and `timePoint` of `C x` (`c`, `G` a list of generators, `r` a box) |
| `reachStandardPolySound` | as `reachStandardSound`, with `X0` (polynomial zonotope, no error box) for `x0`, `G0` | `LinearSys.reachStandardPolySoundFloat` (`reachStandardPolySoundFloat_outer`): the run from the zonotope of all generators, the dependent ones first. Returns `steps`, each with the polynomial zonotopes `timeInterval` and `timePoint` over the factors of `X0` (`id`, `Exp` kept), the box in `E`: a point `x(0)` at the factors `a` has its outputs in the sets at `a`; every dtype; fixtures 15620-15622 |
| `verifySupportFunc` | `A`, `x0`, `G0`, `B`, `uc`, `GU` (with `B`), `Cs`, `C`, `d`, `tFinal`, `minStep`, `fuel`, `growth` (optional, a list of `{"rate", "P"?}`), `steps` (optional, `128`), `shrink` (optional, `1*2^-2`), `trace` (optional) | `LinearSys.verifySupportReducedFloat`, `verifySupportFuncFloat` on the states that the rows see (`LinearSys.outputStates`), proved at every sound dtype for the whole system (`LinearSys.verifySupportReducedFloat_sound`): `verified`, `falsified` with `falsStep`, `falsSpec`, and `iterations`, `timeStep`, `nrSteps`; with `trace` the quantities of each pass (below) |
| `reachKrylovSound` | `A`, `B`, `C` (optional; none: no input, the identity), `x0`, `G0`, `uc`, `GU` (optional), `plans` (per vector: the center, the generators of `G0`, the columns of `B`, each `[[order, steps], …]`), `P`, `L`, `a`, `growth` (optional certificate of `A`), `eps`, `p`, `q`, `timeStep`, `steps`, `zonotopeOrder` | `LinearSys.reachKrylovSoundFloat`, proved an enclosure at every sound dtype (`LinearSys.reachKrylovSoundFloat_outer`); `steps` (`timePoint`, `timeInterval`) of `C x`; every dtype |
| `standardSteps` | `X0`, `eAdt`, `F` (`inf`, `sup`), `order`, `steps`, and `PU`, `Pu` (column), `Cinput` for an input | `LinearSys.standardStepsFloat`, CORA.cpp's `StandardSteps` in its order: the curvature `Cinput` is in the first set over a step, which later steps map (`e^{AΔt}`, `F` and the input solution of one step are inputs, `nearest` only); `steps`, each `R` (over the step) and `tp` (at its end) |
| `initReachPost` | `A`, `X`, `eAdt`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `steps` (at least 1), `wrappingFree` (optional, `false`), and `B` with `U` (set) and `u` (column), both optional | `LinearSys.reachRunInput`, CORA.cpp's `initReach` and `steps - 1` calls of `post` in its order (the center of `U` first joins `u`, rounded as `u + c`, its rounding error in the error box), proved an enclosure at every sound dtype (`LinearSys.IsCanonicalTrajectory.reachRunInput_outer`) for any `eAdt`: the distance of the caller's exponential from the certified enclosure is in the error boxes. `steps`, each `timeInterval`, `timePoint` and the state `hom`, `homTp`, `aux`, `par`, `trans`. Refused for a step that is not positive, fewer than 2 terms, and a set `U` whose error box leaves 0 out. At `nearest` the centers and generators are CORA.cpp's, except `trans`, and from the third step `par`, of the wrapping-free run, where CORA.cpp omits the propagation of the constant part's rest; fixtures 15806-15813 |
| `stepSolutions` | `A`, `timeStep`, `taylorTerms`, and any of `X` with `eAdt`, `V`, `P` with `integral` (optional) | the solutions of one step in CORA.cpp's order, each proved an enclosure at every sound dtype. `homogeneous` is `LinearSys.homogeneousSolutionNear` of `X`, `timeVarying` is `.particularTimeVaryingNear` of the input set `V`. `constant` is `.particularConstantNear` of the set `P` of constant inputs, by the matrix `integral` of `∫ e^{As} ds` if given, else by the series. `affine` is `.affineSolutionNear` of `X` and `P`. `timeVarying` is a zonotope, the others have `timePoint`, `timeInterval`, `curvature`; `null` where the set is not given. Fixtures 15814-15821 |
| `wrappingFreeSteps` | `X0`, `eAdt`, `F` (`inf`, `sup`), `steps`, and `PU`, `Pu` (column), `Cinput` for an input | `LinearSys.wrappingFreeStepsFloat`, CORA.cpp's `WrappingFreeSteps` in its order (the inputs of `standardSteps`, `nearest` only); `steps`, each `tp` (at its end) and `R` (over the step) |
| `blockStep` | `X`, `U`, `u`, `dt`, `eAdt`, `Ainv` (none for a singular `A`), `terms` (`A`, `w`: `Aⁱ` and `Δtⁱ⁺¹/(i+1)!`), `rem`, `F`, `G` (`inf`, `sup`) | `LinearSys.blockStepFloat`, CORA.cpp's `priv_one_step` on one block in its order, the enclosure of the hull `Zonotope.encloseCut` (the inputs are the exponential, the inverse, the powers with their weights and the remainder and correction matrices, `nearest` only); `sets`, each `Z`: at the end of the step, over it, the homogeneous ones, the time-varying and the constant solution, the curvatures |
| `reachInner` | `X0`, `eAt`, `T` (the blocks of the exponential of `[A I; 0 0]Δt`), `order`, `steps`, `B` and `U` for an input, `C` for outputs | `LinearSys.reachInnerCora` (`.reachInnerStatesCora` without `C`), CORA.cpp's `Inner` in its order: per step `e^{AΔt} X + T B U` reduced by `reduceUnderApproxSumCora` (the exponential is an input, `nearest` only); `sets`, each `Z`, the initial set first |

`linearSys.oneStepClosedForm` evaluates, in this order and at every dtype (sound at all of them, `oneStepClosedFormMoved_outer`;
both sets `null` for a step that is not positive, fewer than 2 terms or an error box of `U` without 0), after the center of `U` joined `u`, with `Δt` the float step and the matrix `A` as stored:

1. `B = [|A|Δt]`: `|A|` entrywise `maximum(absolute(inf), absolute(sup))` of the point box `[A, A]`, scaled by `Interval.smul Δt Δt`; `ν = normUpperBound B` (maximum over rows of the row sums, `radius`, rounded up, at least 0).
2. `ηe`: the first `η' ∈ [η, η + 4096)` with `le ν (half (nsmulDown (η'+2) one))`; none, no such order: both sets `null`.
3. `E(Δt,ηe)` entrywise (since !913 every sum below runs to `ηe`, not to `taylorTerms`: `η` below means `ηe`), `W = fun j k => subUp (X.sup j k) (T.inf j k)` with `T = expIntervalTaylor B ηe` and, since this change, `X = expIntervalEnclosure B (ηe + 8)` (`expIntervalTaylor B (ηe + 8)` plus the scalar `expRemainderBound ν (ηe + 8)`, rounded outward; before it was `X = expIntervalEnclosure B ηe`, whose scalar tail past `ηe` was broadcast to every entry). `W` is stored (`materialiseMat`), enters `[F]`, `[G]` and the input solutions (steps 5 and 6), not `[e^{AΔt}]`.
4. `[e^{AΔt}]` by scaling and squaring (`expSquaringFloat Δt Δt 16 s`; before this change, the series of order `taylorTerms` widened by `[-W, W]`, which for a stiff `A` is as wide as `e^{|A|Δt}`): `s` is the first count in `[0, 128)` with `le ν_s (half one)`, `ν_s = normUpperBound (Interval.smul (half^[s] Δt) (half^[s] Δt) [A, A])` (`half` is exact, so this is `‖AΔt‖ / 2^s ≤ 1/2`, the norm bound as in step 1 but of `A`, not `|A|`; none: both sets `null`). Then `M_s = [A·Δt/2^s]` (`Interval.smul (half^[s] Δt) (half^[s] Δt) [A, A]`), `B_0 = expIntervalEnclosure M_s 16 = [subDown(T.inf, R), addUp(T.sup, R)]` with `T = expIntervalTaylor M_s 16` as before (`T₀ = 1`, `T_{k+1} = materialise(matPlus(smul(invFact(k+1)) (matPow M (k+1)), T_k))`, `matPow M (k+1) = materialise(matMul M (matPow M k))`, `matMul` entries by `sumDown`/`sumUp` over the inner index in increasing order, every scalar op directed) and the scalar `R = expRemainderBound (normUpperBound M_s) 16`, then `B_{i+1} = materialise(matMul B_i B_i)` for `i < s`, and `[e^{AΔt}] = B_s`.
5. `PU`, `Pu`: `inputSolutionEntrywiseFloat Δt η W V`, `inputTaylorSumFloat` (`Σ_{i≤η} [Aⁱ Δtⁱ⁺¹/(i+1)!] V`, left to right, term `i` the zonotope image under `intervalInputTerm` = `smul(taylorCoeffBounds Δt (i+1)) (matPow [A,A] i)`) `⊞ [-Δt W, Δt W] V`, with `Δt W` = `mulUp`.
6. `Htp = [e^{AΔt}] X ⊞ Pu` (`[e^{AΔt}]` of step 4) and `Rtp = Htp ⊞ PU`. `[F]` is `intervalCorrectionMatrixEntrywise`: the orders `2..η` summed as `min(T_i.inf,0)` (`sumDown`) and `max(T_i.sup,0)` (`sumUp`), with `T_i = corrCoeffLowTight(i) · r^i/i! · Aⁱ` (`intervalCorrTerm`), widened by `W` (`subDown`/`addUp`). `[G]` takes the orders `1..η` of `intervalConstCorrTerm`, widened by `Δt W` (`mulUp Δt W`). Then `Hti = linComb(X, Htp) ⊞ [F] X` and `Rti = Hti ⊞ PU ⊞ [G] u`, each product `Zonotope.mtimesIntervalMat`.

`Pu` is the Taylor form, no `A⁻¹` (CORA's constant input multiplies by `A⁻¹(e^{AΔt} − I)` for invertible `A`; here the singular-`A` branch is used for all `A`). The exponential is the *interval* Taylor sum with directed roundings, not a point sum or Padé.

The runs and general output models of discrete-time and ARX systems (`Ops/OutputModelOps.lean`) are in CORA.cpp's order at every dtype, bit for bit at `nearest`. `K` is the number of time points. A signal is a matrix with a row per time point, zero if left out, as is a matrix of the system. A box is `{"inf","sup"}`; a list has one entry per time point, a list of lists one per time point and input. The trees `f`, `g` are those of `nonlinearSys` and refused where one is not certified smooth on the boxes of the run (`DynExpr.isRegularCheck`); `k` is the tuning of the interval functions (default 20). Fixtures 15767 to 15781.

| op | fields | definition and result |
|---|---|---|
| `linearSysDT.simulate` | `A`, `B`, `c`, `C`, `D`, `k`, `E`, `F`, `x0`, `u`, `w` (`K - 1` rows), `v`, `K` | `LinearSysDT.simulateFloat` (`mem_simulateFloat`): `((A x + B u) + c) + E w` and `((C x + D u) + k) + F v`; the states `x`, the outputs `y` |
| `linearSysDT.computeGO` | `A`, `B`, `C`, `D`, `K` | `LinearSysDT.generalOutputFloat` (`generalOutputFloat_outer`): `A[k]` is `A^(k+1)`, `B[k][j]` is `A^(k-j) B`, `C[k]` is `C A^k`, `D[k][j]` is `C (A^(k-1-j) B)`, `D` for `j = k` |
| `linearARX.simulate` | `A` (lags 1 to `p`), `B` (lags 0 to `p`), `y0` (the first `p` outputs stacked), `u`, `K` | `LinearARX.simulateFloat` (`mem_simulateFloat`); `y` |
| `linearARX.computeGO` | `A`, `B`, `K` | `LinearARX.generalOutputFloat` (`generalOutputFloat_outer`): the maps `C[k]` of the first outputs and `D[k][j]` of the inputs. CORA.cpp's `G.A`, `G.B` stack them |
| `nonlinearSysDT.simulate` | `n`, `m`, `f`, `g` (default the state), `x0`, `u`, `K`, `k` | `NonlinearSysDT.simulateDynExpr` (`mem_simulateDynExpr`); `x`, `y` |
| `nonlinearSysDT.computeGO` | `n`, `m`, `f`, `g`, `x0`, `u`, `K`, `k` | `NonlinearSysDT.generalOutputDynExpr` (`generalOutputDynExpr_outer`): the nominal run `x`, `y` and the maps `A`, `B`, `C`, `D` of its linearization |
| `nonlinearARX.simulate` | `p`, `m`, `f` (trees of the window, oldest first, and of `u(k-p), …, u(k)`), `y0`, `u`, `K`, `k` | `NonlinearSysDT.simulateDynExpr` of `NonlinearARX.windowTrees` (`eval_windowTrees`); `y` |
| `nonlinearARX.computeGO` | as `simulate` | `NonlinearARX.generalOutputDynExpr` (`generalOutputDynExpr_outer`): from the time point `p - 1` on the window `W` and its maps `A` of the first window, `B[j]` of the input `u(j)`, `F[j]` of the linearization error at `p + j`. CORA.cpp's `C`, `D`, `E` are the last blocks of the rows |
| `nonlinearARX.nonlinearSysDT` | `p`, `m`, `f`, `x`, `u`, `k` | one step of `NonlinearARX.windowTrees` (`eval_windowTrees`): the next window `Y` |
| `linearSys.nonlinearSys` | `A`, `X` | `LinearSys.nonlinearSysDynExpr` (`eval_nonlinearSysDynExpr`, `ofDynExpr_enclosesAt`): the box `Y` of `A x` over `X`, every row from the first term on, and the Jacobian `J` |

`linearARX.reach` has `A`, `B`, `K` and `u` as `computeGO` and `simulate`, `Y0` (the set of the first `p`
outputs, oldest first), `U` (`{0}`) and optionally `V`, a set of output noise. The reply is the output
set `Y` of each time point by `LinearARX.reachFloat` (`reachFloat_outer`), with the noise as further
inputs (`LinearARX.withNoise`, `withNoise_step`), `u(k)` in `u[k] ⊕ U`: CORA.cpp's order at every
dtype, bit for bit at `nearest`.

The reachable sets of nonlinear discrete-time and ARX systems (`Ops/NonlinearReachDTOps.lean`) are in
CORA.cpp's order at every dtype, bit for bit at `nearest`. Common fields: the trees `f`, `tensorOrder`
(2 or 3), `errorOrder` (the order the deviations are reduced to for the quadratic map),
`zonotopeOrder`, `k` (20) and the input set `U` (`{0}`). The model of the trees with their third
derivatives is `NonlinearSys.dynModelThirdFloat` (`dynModelThirdFloat_encloses`); a run whose boxes
leave the domain of a tree is refused.

| op | fields | definition and result |
|---|---|---|
| `nonlinearSysDT.reach` | `n`, `m`, `X0`, `steps` | `NonlinearSysDT.reachFloat` (`reachFloat_outer`; the step `linReachFloat`, its error `linErrorFloat_mem`): the states `R` after each step and the `error` that was added |
| `nonlinearSysDT.reachPoly` | as `reach`, `X0` a polynomial zonotope | `NonlinearSysDT.reachPolyFloat` (`reachPolyFloat_outer`); the sets keep the identifiers they read |
| `nonlinearARX.reach` | `p`, `m`, `Y0` (the window of the first `p` outputs, oldest first), `u` (a row per time point), `K` | `NonlinearARX.reachFloat` (`reachFloat_outer`) for the state-space form `NonlinearARX.stateSpaceTrees` with the past inputs as states (`eval_stateSpaceTrees`): the output sets `Y` of the `K` time points, `u(k)` in `u[k] ⊕ U` |

`linearSysDT.reach` has `A`, `X0`, `U`, the set of the input in the state space (`B U + E W + c`) of
every step, and `order`. The reply `R` has the sets at the times 0 to the number of steps, each the
one step of `LinearSysDT.reach` from the last (`reach_one_outer`); at every dtype.

`linearSysDT.` (`Ops/LinearSysDTOps.lean`) serves the set-based observers of CORA.cpp's
`LinearSysDT::observe` in its order, at every dtype: every estimate holds the state
(`observeStripBasedCoraFloat_outer`, `observePropagationCoraFloat_outer`,
`observeCznCoraFloat_outer`, `observeIntervalCoraFloat_outer`). Every request has the system (`A`; `C`,
`B`, `c`, `D`, `k`, `E`, `F` when it has them), `u` (one row per step, optional) and `y` (one row
per step), `X0`, and `W` (in the space of `E`) and `V` (in that of `F`) if there are any. The data is
`LinearSysDT.observeDataCoraFloat`: `y - D u - k`, `0 + B u + c`, `W` and `V` mapped by `E` and `F`.
CORA.cpp's gains from an inverse or a solve (FRad-B, FRad-C) and VolMin-B's choice (singular
values) are inputs.

| op | fields besides the system | float definition |
|---|---|---|
| `observeStripBased` | `cut` (`alamoFRad`; `columns`, `gain` with `gain` or `gains`, one per step; `bravo` with `choices`, per step per strip the generator, `-1` none), `order` | `LinearSysDT.observeStripBasedCoraFloat` (FRad-A, VolMin-B, PRad-A to PRad-D, FRad-B); `R`, a zonotope per measurement |
| `observePropagation` | `gain` or `gains`, `order` | `LinearSysDT.observePropagationCoraFloat` (PRad-E, Nom-G, FRad-C); `R` |
| `observeInterval` | `gain` | `LinearSysDT.observeIntervalCoraFloat` (Hinf-G); `R`, a box per measurement |
| `observeCzn` | `order`; for CZN-B `gain` or `gains`, else CZN-A; `cZ0` (optional, a constrained set in place of `X0`) | `LinearSysDT.observeCznCoraFloat`; `R`, a constrained zonotope per measurement. Its equality rows grow with the steps and the cost of anchoring them grows fast: a few measurements only |

`krylov.` (`Ops/KrylovOps.lean`) takes `A` a square matrix, `c` a column, `eps` the breakdown threshold,
`tf` or `tFinal` the final time, `tol` the tolerance, `p` Newton steps per norm and `q` squarings
of the exponential (default 20 and 10). Scalars are exact, matrices `{"rows","cols","data"}`. `V` is
the `n × (k+1)` matrix of the Arnoldi vectors `v(1), …, v(k+1)`, `H` the `(k+1) × k` Hessenberg
matrix:

| op | fields | float definition |
|---|---|---|
| `arnoldi` | `A`, `c`, `passes`, `eps`, `p` | `Krylov.arnoldiFloat`; `nu`, `V`, `H` |
| `errorBound` | `A`, `c`, `order`, `tf`, `tol`, `eps`, `p`, `q` | `Krylov.errorBoundFloat`, `Krylov.orderOkFloat` on the Arnoldi data of `order` passes; `nu`, `residuals` (the column norms `ε_j`), `muA`, `muT`, `bound`, `ok`, `V`, `H` |
| `subspace` | `A`, `c`, `k0`, `step`, `tf`, `tol`, `eps`, `p`, `q`, `fuel` (default `n + 1`) | `Krylov.subspaceFloat`; `order`, `ok`, `bound`, `nu`, `V`, `H` |
| `lyapunovCertificate` | `A`, `P`, `L` (`n × n`), `a`, `growth` (optional, `0`) | `Krylov.lyapunovCertificateFloat`; `ok`, `lower`, `upper`, `rate` |
| `restartedBound` | `A`, `P`, `L`, `a`, `growth`, `dt`, `eps` (columns of one length `N`), `p`, `q` | `Krylov.restartedErrorBoundFloat`, `Krylov.restartedErrorOkFloat`; `bound`, `windowsOk`, plus the `lyapunovCertificate` fields |
| `windows` | as `subspace` with `tFinal` for `tf`, and `timeStep`, `taylorTerms`, `zonotopeOrder` | `Krylov.windowsFloat`: `LinearSys.reachFloat` on `ẏ = T y`, `y(0) = e₁`, `T` the first `order` columns of `H`; `timeInterval`, `timePoint` (`null` unless `ok`), plus the `subspace` fields |

The restart windows (`linearSys.reachKrylovSound`, `linearSys.verifyKrylovPass`) scale their start by
`Krylov.startNormFloat`: `ν = normUp p x`; if `le ν 0`, then with `m = maximumOver_i |x_i|` the scale is
`1` for `le m 0`, else `mulUp(m, normUp p (divUp(x_i, m)))`. A start whose squares underflow has a
nonzero scale that way; every other start keeps `normUp p x`.

`krylov.errorBound` and `krylov.subspace` evaluate, in this order and at every dtype (the accepted
order meets `tol` for every `A`, `Krylov.subspaceFloat_error_le`):

1. `ν = normUp p c` (`sqrtUp` of the sum of squares, summed from the last entry); `v(1)_r = divUp(c_r, ν)`.
2. Pass `k` (`arnoldiFloat`). First `w_r = dotUp(A_r, v(k))` (summed from the last entry). Then for `j = 1..k`: `h_j = dotUp(w, v(j))`, then `w_r := subUp(w_r, mulUp(h_j, v(j)_r))` for all `r` (modified Gram–Schmidt, `w` updated before the next `h`); `h_{k+1,k} = normUp p w`; `v(k+1) = divUp(w_r, h_{k+1,k})`, or `0` when `le h_{k+1,k} eps`. Column `k` of `H` is `h_1..h_k, h_{k+1,k}`, zero below.
3. `ε_j` for `j < k`: entry `r` of the residual of column `j`, `lo = subDown(dotDown(A_r, v(j)), sumUp_i mulUp(h_{i,j}, v(i)_r))`, `hi = subUp(dotUp(A_r, v(j)), sumDown_i mulDown(h_{i,j}, v(i)_r))` over `i = 1..j+1`, `max(|lo|, |hi|)`; `ε_j = normUp p` of the column.
4. `μ_A = quadBoundUp A`, `μ_T = quadBoundUp T_k`, `T_k` the leading `k × k` block of `H`: `maximumOver_i addUp(M_ii, halfUp(sumUp_{j≠i} addUp(|M_ij|, |M_ji|)))` (the maximum seeded at the last row); `μ = maximum(0, maximum(μ_A, μ_T))`.
5. The decay product `acc_0 = normUp p v(k+1)`, `acc_j = divUp(mulUp(mulUp(acc_{j-1}, |h_{j+1,j}|), t), maximum(1, nsmulDown(j, 1)))` for `j = 1..k`: no factorial is formed.
6. `S = sumUp_{j<k} ε_j`; `ρ = normUp p` of `max(|subDown(c_r, mulUp(ν, v(1)_r))|, |subUp(c_r, mulDown(ν, v(1)_r))|)`.
7. `bound = mulUp(expUp q (mulUp(t, μ)), addUp(mulUp(|ν|, addUp(acc_k, mulUp(S, t))), ρ))`. `ok` holds when `1 ≤ k`, `le(mulUp(t, μ), nsmulDown(2^{q-1}, 1))` and `le(bound, tol)`. At `nearest`, `sqrtUp` and `expUp` are the machine's.
8. `subspace`: Arnoldi is run for `min(k0, n)` passes; the order is tried, and while it is not accepted and below `n`, grows to `min(k + step, n)` (Arnoldi rerun from scratch, the passes are the same ones), at most `fuel` times. The bound is that of the order returned.

**Linear systems with white noise.** `linProbSys.noiseCovariance` (`A`, `C`, `time`, `halvings`, `order`) replies the boxes `noise` of
`Σ_s(time)` and `flow` of `e^{A time}` (`LinProbSys.noiseCovarianceFloat`, `mem_noiseCovarianceFloat`), and `above`, a symmetric matrix above
every symmetric one of `noise` (`Interval.loewnerUpper`). `linProbSys.step` is one step of the laws with the means `x0`, `G0` and the
covariance `sigma` (`LinProbSys.probStepFloat`, `probStepFloat_outer`): `A`, `B`, `uc`, `GU`, the certificate and `curvature` as in
`linearSys.reachStandardSound`, the noise matrix `C`, `gamma`, `timeStep`, `zonotopeOrder`, `halvings` and `order` of the noise and
`precision` of the roots. It replies the means `timeInterval`, `timePoint` and the covariances `sigmaInterval`, `sigmaPoint`. Fixtures
32113 to 32120, at `nearest` 32212, 32213.

**The error of the constant flow.** `linearSys.trajectoryError` (`A`, `u`, the flows `f1`, `f2`, the zonotope `R` of the starts, `tMin`,
`tMax`, `tCenter`, `order`, `normal`) replies the zonotope `error` and the boxes `coefficient` (n) and `offset` (1), CORA's `E_err`,
`c_tilde` and `d_tilde` (`LinearSys.trajectoryErrorFloat`, `trajectoryErrorFloat_outer`). Fixtures 32121 to 32124 (the last refused), at
`nearest` 32214.

**A step of the inner reach.** `nonlinearSys.innerError` (`n`, `m`, `f`, `p`, the constant input `u`, the box `X` of the start set,
`abstrerr`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `enlarge`, `fuel`) replies the linearization `A`, its point `xs`, the zonotope
`error` of all `x(dt) - e^{A dt} (x(0) - xs)` and the next `abstrerr` (`NonlinearSys.innerErrorFloat`). `nonlinearSys.innerCut` (`A`,
a computed `e^{A dt}` `M`, its inverse `K`, `timeStep`, the polytope `C`, `d`, its box `X`, `xs`, `error` and the box `Y` of the
polytope `normal`, `offset0`) replies the polytope `normal`, `offset` at the end, `offset0`, and the box of the error by `center` and
`radius`; `offset` is `null` where `K M` is far from the identity (`NonlinearSys.innerCutFloat`). `nonlinearSys.innerBoxHeld` (`C`,
`d`, `X`) replies whether `X` is proved to hold the polytope (`Interval.holdsRows`, an exact certificate). A run of such steps holds
reachable states only (`NonlinearSys.innerReachFloat_subset_reachSetExact`). Fixtures 32125 to 32131, at `nearest` 32215, 32216.

**The outer backward set at the end time.** `linearSys.backReachPoint` takes the system `A` with a computed `e^{A dt}` `M` and its
integral `T`, `timeStep`, `steps`, and the target `C`, `d`. `B`, `cu`, `Gu` give the input set `B (cu + Gu [-1, 1])`, and `E`, `cw`,
`Gw` the disturbance set. `z` is a point and `Y` a box of the result, the halfspaces `normal`, `offset`. They hold every state from
which some disturbance reaches the target whatever the input does, if `nonlinearSys.innerBoxHeld` proves that `Y` holds them
(`LinearSys.backReachPointFloat`, `backReachPointFloat_outer`). `offset` is `null` without a distance of the matrices or if `z` is
not in the set. `linearSys.backReachRows` replies the rows before the box: `normal`, the 1-norm `spread` of the error of each, and
`offset`. If no `y` satisfies `C y <= offset`, no state is forced into the target (`backReachRowsFloat_empty`). Fixtures 32133 to
32136, at `nearest` 32217. Fixture 32132 is `linearSys.sampledDistance` on a triangular matrix.

**`curvature`.** The steps of `linearSys.reachStandardSound`, `reachAdaptiveSound`, `verifyZonotopePass`, `verifyZonotopeRun` and
`hybridAutomaton.reachSound` bound how far the flow bends away from the line between the ends of a step. `"matrix"` (also when
absent) bounds `F_t z + G_t u` from the boxes `[F]` and `[G]`, as CORA. `"speed"` bounds the same vector as `G_t (A z + u)`
(`LinearSys.step_verifySpeedCurvatureFloat`): near an equilibrium the two terms cancel, and the bound shrinks with the speed.
Both are proven by `LinearSys.verifyZonoStepFloat_sound`. Any other value is refused.

`krylov.lyapunovCertificate` and `krylov.restartedBound` bound the growth of `e^{tA}` in a Lyapunov weight `P`
(symmetric, e.g. the solution of `A*P + PA = -I`, from anywhere: it is checked, not trusted), for a stable
non-normal `A` whose Gershgorin bound `μ_A` is large; `L` is a factor of `P - aI` (a Cholesky factor of `P`
shifted by `a`, `0 < a`). `growth` is a `σ ≥ 0` for a matrix that is not stable: `P`
solves `(A - σI)*P + P(A - σI) = -I`, which has a solution for every `σ` above the real parts of the
eigenvalues. With `σ = 1/T` over a horizon `T`, the errors of an undamped oscillator or an integrator
grow by at most `√(b/a) e`, a power of `T`, and not by `e^{μ_A T}`. They evaluate, in this order and at every dtype (an accepted weight has
`a' x*x ≤ x*Px ≤ b x*x` and `x*PAx ≤ μ x*Px`, so `‖e^{tA}‖₂ ≤ √(b/a') e^{μt}`,
`Krylov.lyapunovCertificateFloat_norm_exp_le`):

1. `LL↓ = matMulDown(Lᵀ, L)`, `LL↑ = matMulUp(Lᵀ, L)` (`dotDown`/`dotUp`, summed from the last entry); `C_E,ij = maximum(|subDown(subDown(P_ij, d), LL↑_ij)|, |subUp(subUp(P_ij, d), LL↓_ij)|)`, `d = a` on the diagonal and `0` off it.
2. `ρ_E = quadBoundUp C_E`; `lower = subDown(a, ρ_E)`; `upper = quadBoundUp P`.
3. `PA↓ = matMulDown(P, A)`, `PA↑ = matMulUp(P, A)`; `lo = addDown(addDown(PA↓_ij, PA↓_ji), d)`, `hi = addUp(addUp(PA↑_ij, PA↑_ji), d)`, `d = 1` on the diagonal and `0` off it; `C_W,ij = maximum(|subDown(subDown(lo, mulUp(σ, P_ij)), mulUp(σ, P_ij))|, |subUp(subUp(hi, mulDown(σ, P_ij)), mulDown(σ, P_ij))|)` (`lo` and `hi` themselves for `σ = 0`).
4. `ρ_W = quadBoundUp C_W`; `gap = subDown(1, ρ_W)`; `rate = addUp(σ, neg(divDown(gap, addUp(upper, upper))))`.
5. `ok` holds when `P_ij ≤ P_ji` and `P_ji ≤ P_ij` for all `i, j` (`le`), and `ltStrict(0, lower)`, `ltStrict(0, gap)`, `ltStrict(0, upper)`. Cost: the two products, `O(n³)` once per system (`PA` in `O(n nnz(A))` for a sparse `A`, `L*L` needs the dense factor); the rest `O(n²)`.
6. `restartedBound`: `root = sqrtUp(p, upper)`, `β_0 = 0`, `β_{j+1} = addUp(mulUp(expUp(q, mulUp(rate, Δt_j)), β_j), mulUp(root, ε_j))`, `bound = mulUp(β_N, sqrtUp(p, divUp(1, lower)))`: the 2-norm error of `N` restarted windows of lengths `Δt_j` and local 2-norm errors `ε_j` (`Krylov.restartedErrorBoundFloat_sound`). `windowsOk` holds when `ok`, `q ≥ 1` and, for every `j < N`, `le(0, Δt_j)` and `le(mulUp(rate, Δt_j), nsmulDown(2^{q-1}, 1))`; the bound is a certificate only then.

`krylov.windowBound` is the error at every time of the next restart window, in the same weight (`Krylov.windowErrorBoundFloat_sound`, from `Krylov.restarted_error_le_weighted_inside`), and the carry CORA.cpp's `KrylovWindows` reports. Its fields are those of `restartedBound` and `length`, the length of the window in question (`0` if absent, which is enough for a nonpositive rate). `dt` holds the lengths of the `N` finished windows, `eps` the `N + 1` local 2-norm errors (the last one that of this window) and `g` the Gershgorin carry of the same window, `e^{Δt μ_A} E_prev + ε_N` as CORA.cpp forms it (the oracle takes it as given). Steps 1-5 are those of `lyapunovCertificate`, then:

6. `β_0 = 0`, `β_{j+1} = addUp(mulUp(expUp(q, mulUp(rate, Δt_j)), β_j), mulUp(root, ε_j))`, `root = sqrtUp(p, upper)`, as in `restartedBound`, for `j < N`.
7. `g_N = expUp(q, mulUp(maximum(0, rate), length))`, `1` for a nonpositive rate; `bound = mulUp(addUp(mulUp(g_N, β_N), mulUp(root, ε_N)), sqrtUp(p, divUp(1, lower)))`: a decay of `β_N` inside the window is not counted, the local error enters once through `√b`, and `1/√a` is applied last.
8. `carry = minimum(g, bound)` (`Krylov.carryMinFloat_sound`: both are bounds of the same error, so is the smaller). In CORA.cpp the choice is `if (!(error <= inside)) error = inside`, which differs from `minimum` only for a NaN `g`.
9. `windowsOk` holds when `restartedBound`'s does, `le(0, length)` and `le(mulUp(maximum(0, rate), length), nsmulDown(2^{q-1}, 1))`; `bound` and `carry` are certificates only then, and `carry` only if `g` bounds the error too (fixtures 14020-14055). The local error of the window is within `ε_N = errorBoundFloat(T)` at every time of the window, with no further hypothesis (`Krylov.windowErrorBoundFloat_sound_of_errorBoundFloat`, from `Krylov.error_le_errorBoundFloat`, which bounds the error at every `s ≤ t`).

CORA's test is `ν h_{k+1,k} Π_{j<k} h_{j+1,j} t^k/k! ≤ tol` (its `k!` is infinite from `k = 171`): the
decay product above is the same quantity, and the bound equals it plus `ρ` and the residuals' share
(both tiny for a stable Arnoldi) when `μ = 0`, the nonexpansive case; a `μ > 0` costs the factor
`e^{tμ}`, which CORA does not have and the error of a non-dissipative `A` does.

`location.` and `transition.` (`Ops/HybridOps.lean`; the hybrid-automaton steps of CORA.cpp's benchmarks).
A location's flow is the system's fields `A`, `B`, `c`, `E` at the top level, with the input sets `U`,
`W` (zonotopes of the input and disturbance spaces, the origin when absent); the invariant and the
transitions are not needed by these steps. A polytope is `{"A","b","Ae","be"}`, a constrained
zonotope `{"c","G","A","b"}`, a zonotope `{"c","G"}` (`E`, the error box, is zero when absent); `Bs`
and `R` are lists:

| op | fields besides the system | float definition |
|---|---|---|
| `location.potInt` | `guards` (polytopes), `targets` (target location of each guard), `finalLoc`, `R` (zonotopes) | `Location.potInt`; `hits`, `[transition, set]` pairs, 0-based. A guard's equality rows `Ae x = be` separate a set from either side, as the inequality rows do (batch 11; before, only `A x <= b` were tested, so a hyperplane guard listed every set) |
| `location.calcBasis` | `n`, `enclose` (`"box"`, `"pca"`, `"flow"`, or a list), for `pca` and `flow` the sets `R` (zonotopes) and, for a hyperplane guard, `hyperplane` (`{"normal"}`, for `flow` also `d`), for `flow` also `A` and `c` (default 0), optionally `k` (square-root steps where the format has no root of its own, default 8) | `Location.calcBasisBox`, `Location.calcBasisPcaFloat` (ten cyclic Jacobi sweeps on `G Gᵀ`, columns by decreasing eigenvalue), `Location.calcBasisFlowFloat` (Gram-Schmidt of the linear flow `A x + c` at the mean center, an error where the flow vanishes, fixtures 15930, 15931). The last two are orthogonal up to rounding only. Reply: `B`, one matrix per entry |
| `location.guardGroups` | `hits`, `[transition, set]` pairs as `location.potInt` returns them | `Location.guardGroups`: CORA's `aux_groupSets` and `aux_removeGaps`; `groups`, one `{"transition","sets","minInd","maxInd"}` per crossing, in CORA's order (split-off parts to the front, newest first) |
| `location.guardOrient` | `invariant` (`A`, `b`), `hyperplane` (`normal`, `d`) | `Location.guardOrientFloat?`: `normal`, `d` pointing out of the invariant where one of its rows certifies the side, else `null` (not CORA's test of a center; fixtures 18124-18135) |
| `location.guardInward` | `n`, `m`, `f` (trees), `U`, `invariant`, `guard` (polytope or `constraints`), `R` (polynomial zonotopes), `split`, `p`, `piSteps`, `rootSteps` | `GuardRegion.inwardFloat`: `inward`, per set `true` where no stay of positive length leaves through the guard (`inwardFloat_sound`; `checkFlow` of a nonlinear flow; fixtures 18100-18109) |
| `location.guardCut` | `n`, `guard` (`constraints`), `R`, `tol`, `p`, `piSteps`, `rootSteps` | `GuardRegion.cutFloat` of a level-set guard: `Z`, holding every state of the sets in the guard, `null` where there is none (`cutFloat_outer`, certified, not CORA.cpp's arithmetic, fixtures 18110-18117). A polytope guard is described below |
| `location.guardMiss` | `n`, `guard` (polytope or `constraints`), `R`, `split`, `p`, `piSteps`, `rootSteps` | `GuardRegion.missFloat`: `miss`, per set `true` where it is proved clear of the region (`missFloat_sound`; fixtures 18118-18123) |
| `location.checkFlow` | `hyperplane` (`{"normal","d"}`), `R` | `Location.checkFlowFloat`; `keep`, the indices of the sets the flow may carry through |
| `location.guardIntersect_zonoGirard` | `Bs`, `R0`, `R`, `normal`, `gamma` | `Location.guardIntersectZonoGirardFloat` (a dual bound, not Girard's dichotomic search); any bases, not only orthogonal ones: member `i` is `Bs[i] zonotope(I)` plus `[I - B Bᵀ] zonotope(X)` (`Location.zonoGirardMemberFloat`) unless the defect box is exactly zero; `zB` |
| `location.guardIntersect_nondetGuard` | `Bs`, `R0`, `R`, `guard` (constrained zonotope, or a polytope `{"A","b","Ae","be"}`), `fmPasses`, `box` (polytope guard only) | `Location.guardIntersectNondetFloat`; for a polytope guard `Location.guardIntersectNondetHFloat`: the parallelotope cut by `ConZonotope.intersectHPolytope`, the cut boxed by `ConZonotope.box`. Any bases, not only orthogonal ones, as `location.guardIntersect_zonoGirard`. Evaluation order per basis `B`, with `X` the joined boxes of the sets `R0 :: R`: the box `I` of the sets in `B`, the parallelotope `P = orthDefect(B zonotope(I))`, the cut `P ∩ guard`, its box `I'` in `B`, the member `orthDefect(B zonotope(I'))`, where `orthDefect(Z)` is `Z` plus `[-r, r]` (`Location.orthDefectFloat`, `r_i = Σ_j max\|E_ij\| · max\|X_j\|`, `E = I - B Bᵀ` rounded outward) unless `E` is exactly zero. The box modes: `box` `"fm"` (default) is `intervalTight` with `fmPasses` passes, `"cert"` is `intervalCert` (no `fmPasses`), `"both"` the intersection of the two; `zB` |
| `location.guardIntersect_conZonotope` | `Bs`, `R0`, `R`, `guard` (as above), `guardOrder`, `fmPasses`, `box` (polytope guard only) | `Location.guardIntersectPolytopeFloat` on the sets reduced to `guardOrder` (`Reduce.reduce`); for a polytope guard `Location.guardIntersectPolytopeHFloat`, the cuts boxed by `ConZonotope.box` (`box` as above). Any bases: member `i` is `orthDefect(B_i zonotope(I_i))` for the joined box `I_i` of the cuts in `B_i`, as in `location.guardIntersect_nondetGuard` with `X` the joined boxes of `R0 :: R` (after the reduction to `guardOrder`); `zB` |
| `location.reach` | `X0`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder` | `Location.reachFloat`: one stay, the windows of `reachFloatInput` over the whole horizon, no invariant exit; `timeInterval` |
| `location.pinCrossing` | `A`, `V`, `normal`, `gamma`, `dt`, `P0` (zonotopes), per window of the crossing `counts` members of `sets` and `stops` (zonotopes) and `starts`, `ends` | `Location.pinCrossingFloat` (`pinCrossingFloat_outer`): `zB`, the set on the hyperplane, with `start`, `end` of the crossing; `zB` is `null` where it is not pinned |
| `location.guardIntersect_levelSet` | `n`, `f` (tree), `R` (zonotopes), `tol`, `p`, `k`, `steps` | `Location.guardIntersectLevelSetFloat` (`guardIntersectLevelSetFloat_outer`): the reply of `levelSet.intersectSound` for the union of the cut intervals of the sets; bit for bit CORA.cpp's arithmetic |
| `transition.jump` | `W`, `w`, `Rg` | `Transition.jumpFloat`, `W Rg + w`; `Z` |

`linearReset.`, `nonlinearReset.` and `parallelHybridAutomaton.` (`Ops/ResetOps.lean`) serve CORA.cpp's
composition of resets and of the locations of a parallel hybrid automaton in its order, at `nearest` only (a
guaranteed dtype is refused). A missing `B` is a reset without inputs, a missing `c` a zero offset. A bind is
`[c, i]`: output `i` of component `c`, or global input `i` if `c` is `-1`.

| op | fields | definition; reply |
|---|---|---|
| `linearReset.lift` | `A`, `B`, `c`, `N`, `M`, `stateBind`, `inputBind`, `identity` | `LinearReset.lift`, `liftInput`; `A`, `B` (if `M > 0`), `c`. The empty reset with `identity` is `eye` |
| `linearReset.synchronize` | `resets` (`A`, `B`, `c` each), `idStates` | `LinearReset.synchronizeCora`; `A`, `B`, `c` |
| `linearReset.resolve` | `A`, `B`, `c`, `outputs` (the `C` of each component on the joint state), `inputBinds` (per component) | `LinearReset.resolveCora`; `A`, `B` of the global inputs (if any), `c` |
| `linearReset.nonlinearReset` | `A`, `B`, `c` | `LinearReset.nonlinearResetCora`; the trees `f` |
| `nonlinearReset.lift` | `program`, `f` (step indices), `N`, `M`, `stateBind`, `inputBind`, `identity` | `NonlinearReset.liftCora`; `f` or `raised` |
| `nonlinearReset.synchronize` | `program`, `resets` (step indices each), `q`, `idStates` | `NonlinearReset.synchronizeCora`; `f` or `raised` |
| `nonlinearReset.resolve` | `program`, `f`, `n`, `outputs` (step indices per component), `inputBinds` | `NonlinearReset.resolveCora`; `f` or `raised` |
| `linearReset.synchronizeSound` | `resets` (`A`, `c` each, no `B`), `idStates` | `LinearReset.synchronizeFloat` (`synchronizeFloat_outer`, `_offset_outer`); `A` and `c` as `{"inf","sup"}`. Every dtype, as all the ops below (`Ops/ResetSoundOps.lean`); fixtures 15746 to 15762 |
| `linearReset.resolveSound` | `A`, `B`, `c`, `components` (`C`, `D` and `q` or zero, `stateBind`, `inputBinds`) | `LinearReset.resolveFloat` (`resolveFloat_outer`); `A`, `B`, `c` as `{"inf","sup"}`. A bind is `[c, i]`, the output `i` of the component `c`, or the global input `i` for `c = -1`. Refused, by the hypotheses of `resolve_apply`: a repeated `stateBind`, a nonzero of `D` at an input bound to an output, an input of a component that reaches a state of another |
| `linearReset.nonlinearResetBox` | `A`, `c`, `X` | `Transition.toNonlinearResetFloat` (`toNonlinearResetFloat_encloses`): the box `Y` of `A x + c` over `X` |
| `nonlinearReset.evaluateBox` | `n`, `m`, `f` (trees as in `nonlinearSys`), `X`, `U`, `k` (tuning, default 20) | `NonlinearReset.FloatModel.ofDynExpr` (`ofDynExpr_encloses`, `evaluate_mem_evaluateFloat`); the box `Y`. The trees must be total (`DynExpr.isTotal`): no `log` or `tan`, no negative power, a quotient by a nonzero constant only |
| `nonlinearReset.liftBox` | `f`, `N`, `M`, `stateBind`, `inputBind`, `identity`, `X`, `U`, `k` | `NonlinearReset.FloatModel.lift` (`Encloses.lift`); `Y`. A repeated `stateBind` is refused |
| `nonlinearReset.synchronizeBox` | `n`, `m`, `resets` (trees each), `idStates`, `X`, `U`, `k` | `NonlinearReset.FloatModel.synchronize` (`Encloses.synchronize`); `Y` |
| `nonlinearReset.resolveBox` | `n`, `f` (inputs of all components stacked), `components` (`h` the output trees, `stateBind`, `inputBinds`), `X`, `U` (the global input), `k` | `NonlinearReset.FloatModel.resolve` (`Encloses.resolve`); `Y`. The output trees read globally bound inputs only (`resolve_apply`), else refused |
| `transition.synchronizeSound` | `n`, `transitions` (`guard`, `A`, `c`, `target`, `component`), `idStates`, `locID` | `Transition.synchronizeFloat` (`synchronizeFloat_encloses`); `guard`, `A` and `c` as `{"inf","sup"}`, `target` |
| `parallelHybridAutomaton.mergeFlows` | `N`, `components` | `ParallelHybridAutomaton.mergeFlowsLinearCora`; `A`, `B` (if global inputs), `c` |
| `parallelHybridAutomaton.mergeTransitionSets` | `N`, `components` | `ParallelHybridAutomaton.mergeTransitionSetsCora`; `transitions` (`guard`, `A`, `B`, `c`, `target`) |

The `program` is that of `global.expr`, the trees are printed as its `trees`. A component in its location has
`stateBind`, `inputBinds`, the output `C` (default the identity), the flow `A`, `B`, `c`, `locations`, `location`, the
`labels` of all its transitions (in any location) and the `transitions` of its location (`guard` polytope, `A`, `B`,
`c`, `target`, `label`). The invariants of a location product are `polytope.lift` and `polytope.and`.

`hybridAutomaton.reach` (`Ops/HybridOps.lean`): CORA's loop of `hybridAutomaton/reach`, `HybridAutomaton.reachQueueFloat`.
Fields: `locations` (a list; each has the flow `A`, `B`, `c`, `E`, the sets `U`, `W`, `timeStep`, the `invariant` polytope
and `transitions`, a list of `{"guard" (polytope), "W", "w", "target"}`, the reset `x -> W x + w`), `startLoc`, `R0`,
`tStart`, `tFinal`, `taylorTerms`, `zonotopeOrder`, and optionally `finalLoc` (default: none), `fuel` (default 1000) and
`checkFlow` (default `true`, as CORA).
`guardIntersect` must be `"zonoGirard"`. `enclose` must be `["box"]` or `["pca"]`, the two with a float definition: `pca` takes a basis per crossing from the sets the cut keeps, `Location.calcBasisPcaFloat` with the normal of the guard's first equality row, beside inequality rows too (fixtures 15556, 15557, a ball whose guard is `x = 0`, `v <= 0`), and the optional `k` of `location.calcBasis`. A list of several bases would start the next stay from a zonoBundle, which the stay does not take. a guard must be a
bare hyperplane (one equality row, no inequality rows, no slack), else the op fails, as it does where the queue is not
empty after `fuel` entries. `branches`: per analysed stay `loc`, `parent` (the branch that produced it, null for the
first), `timeInterval` (the sets, up to and including the first certified disjoint from the invariant) and `tStart`
(lower and upper end of the start time, exact). A stay of `floor((tFinal - lower)/timeStep + 1e-9)` steps, as MATLAB's
`tStart:timeStep:tFinal`; the jump time of a crossing is `[lower + first*dt, upper + (last+1)*dt]`, the first and last set
of the group before `checkFlow`, as CORA's `minInd`, `maxInd`.

Evaluation order of a pass, as CORA's `guardIntersect.m`: the stay (`Location.stayFloat`), the hits (`Location.potInt`),
the crossings (`Location.guardGroups`), and per crossing, with `checkFlow` on, the filter of its sets (`Location.queueSetsFloat`:
the normal of the guard turned out of the invariant, `Location.guardOrientFloat?`, then `Location.checkFlowFloat`; the crossing
is dropped when no set is kept), then the cut (`zonoGirard`, `'box'` basis) and the reset. Differences from CORA. `checkFlow`
drops a set only when its flow component along the normal is certified `< 0` (CORA: `<= 0`, which loses a run tangential to the
guard). The side of the invariant is read from an invariant row equal to the guard normal or its negation with a bound at most
the guard's offset (CORA: the center of the first set); a crossing without such a row is not filtered. The normal is not
normalised (identical for a unit normal). Not modelled: the swap of a lone hyperplane hit for the time-point set, the
specifications. Enclosure: `HybridAutomaton.reachQueueFloat_outer`, for runs that end one step before `tFinal`; with `checkFlow` on
for runs with positive dwell time at every jump (a run that jumps at once from a state on the guard is not claimed), with it off
for every run.

`hybridAutomaton.reachSound` (`Ops/HybridOps.lean`): `HybridAutomaton.reachSoundFloat`, the reach that holds every run up to
`tFinal` (`HybridAutomaton.reachSoundFloat_outer`), with the options of CORA.cpp's benchmarks. Fields as `hybridAutomaton.reach`
(no `taylorTerms`), but `R0` is a bundle `{"Zs": [...]}`, a guard is any polytope, `enclose` a list of `"box"` and `"pca"` (one
member per basis), and `guardIntersect` is `"zonoGirard"` (a guard with an equality row), `"nondetGuard"` (`box`, `fmPasses`) or
`"conZonotope"` (`guardOrder`, `box`, `fmPasses`), as the ops `location.guardIntersect_*`. A location may carry a Lyapunov
certificate of its `A`, `P`, `L`, `a` and `growth`, as `linearSys.reachStandardSound`; it is checked, and it bounds the carried
rounding errors where the infinity norm of an undamped `A` lets them grow. `curvature` holds for every location, as
`linearSys.reachStandardSound`. `branches`: per stay `loc`, `parent`, `sets` (the bundle
over every step) and `times` (the two ends of the times of every set, `tStart` included).

Order of a stay from an entry `[tlo, thi]`, `H = tFinal - tlo`: step `k` starts at `k dt` (a product, not a sum). There is no step
if `H <= k dt`, and a last step of the length `H - k dt` if that is below `(1 - 2^-30) dt`. Every other step is a full one, the last
one if its set is certainly outside of the invariant. A step is that of `linearSys.reachStandardSound`, per member of the start bundle. Crossings are
the consecutive sets that may meet a guard. For a hyperplane guard crossed at a speed of one sign, within `2^-10 dt` of the start
or the end of the first step, the crossing is that time-point set, widened by the time left (`Location.pinCrossingFloat`): the sound
form of CORA's swap of a lone hit. `checkFlow` drops a set if one of its members certainly flows into the invariant. The cut is
`Location.guardCutFloat`. An op fails if a stay has no enclosure or the queue is not empty after `fuel` entries.

**The verdict** (`reachSound` and `reachSoundNonlinear`): with `specs`, a list of `{"set": {"A", "b"}, "kind": "safeSet" |
"unsafeSet" | "invariant", "window": {"lo", "hi"}, "locations": [...]}` (`window` and `locations` optional, no location:
everywhere), the reply also has `verified` (`HybridSoundBranch.checkFloat`). Every set of every branch is checked against every
specification of its location whose window meets the times of the set, exactly, without a tolerance; a specification of one
instant is checked on the sets over the steps that hold it. A window that does not meet `[tStart, tFinal]` is not verified, and
so is a reach that gives no branches (the reply is then `verified: false` alone instead of an error). `verified: true` means that every
state of every run up to `tFinal`, the states after the jumps among them, satisfies every specification of its location whose
window holds its time (`HybridAutomaton.reachSoundFloat_verified`, `ExprAutomaton.reachSoundFloat_verified`). Runs into
`finalLoc` are not followed, and with `checkFlow` (default, linear flows) the stays before a jump are positive.

`hybridAutomaton.reachSoundNonlinear`: `ExprAutomaton.reachSoundFloat` (`ExprAutomaton.reachSoundFloat_outer`), the same for
nonlinear flows. Fields: `n`, `locations` (each with the trees `f` of `nonlinearSys.`, optionally `m` and `U`, the `invariant`,
`transitions` and `timeStep`), `taylorTerms`, `zonotopeOrder`, `p` (tuning of the elementary functions), optionally `enlarge` (CORA's
1.1) and `rounds` (10000) of the error loop, and the other fields as above. A step is `nonlinearSys.linReach` with `errorBound:
"loop"` and `linearStep: "closedForm"` from the last step's error, both sets reduced to `zonotopeOrder`; no crossing is pinned and
`checkFlow` is not applied.

`hybridAutomaton.reachSoundPoly`: `RegionAutomaton.reachFloat` (`RegionAutomaton.reachFloat_outer`), the same over polynomial
zonotopes, with level sets. `R0` and the `sets` of a branch are polynomial zonotopes. A guard or an invariant is a polytope or
`{"constraints": [{"f": tree, "op": "eq" | "le"}]}`, the states with `f(x) = 0` or `f(x) <= 0` for every constraint. `alg` is
`"lin"` (`nonlinearSys.linReachPoly` with the error loop, `tensorOrder`, `errorOrder`, `intermediateOrder`) or `"poly"` (one pass of
`nonlinearSys.linReachPolyAdaptive` at `timeStep`, with `redFactor` and `rootSteps`). Further optional fields: `piSteps` (8), `steps`
(60) and `tol` (0) of the level set ops, `rounds` (100). The other fields are as above.

Order of a step of `reachSoundPoly`: the step from the end set of the last one, its guess the last error (`lin`) or `enlarge` times
it rounded up (`poly`), 0 at first; then both sets by `reduceCora` to `zonotopeOrder`. A set misses a level set if for one
constraint the range over the box of its zonotope lies above 0 (below 0 for `eq`), or `tightenDomain` leaves nothing (`eq`). The cut
by a level set joins the boxes of the sets, applies `levelSet.tightenDomain` with every `eq` and `levelSet.intersectSound` with the
first; the cut by a polytope is `Location.guardCutFloat` on the zonotopes, its first member. A reset is `W S + w`.

Every op that cuts by `Location.guardCutFloat` swaps the ends of a box that cross by at most `2^-40` of its largest entry
(`step_cutClose`) before it asks whether the box is empty: along the normal of a hyperplane the box is a point, whose ends rounding to
nearest may cross, and the crossing was lost. Fixtures 14980-14983, at `nearest` 14990-14995; 14995 is a loop without a round.

With `checkFlow: true` (default false) `reachSoundPoly` leaves out a window at a guard if the flow certainly points into the
invariant wherever the window meets the guard (`GuardRegion.inwardFloat`). It needs a function `h` that a row or constraint of the
invariant bounds by zero from above and one of the guard from below; without one nothing is left out. The box of the window is
contracted to `h = 0` (`tightenDomain`). There the sum of the products of the ranges of `dh/dx_j` and `f_j` must be below zero. The
statement is then for runs whose stays before a jump have a positive length, as for `reachSound`.
Fixtures 15105, 15106, at `nearest` 15114, 15115.

`guardSplit` (default 0) of `reachSoundPoly`: where the box of a window neither misses the guard nor, with `checkFlow`, points
inward, its zonotope is halved along its longest generator (`splitLongestGen`), and the test has to pass on both halves, up to so
many halvings deep (`Zonotope.allPieces`, `exists_box_of_allPieces`). A polytope guard is tested without boxes, so nothing is
split for the miss. The end of the tube at the invariant is tested without splitting. Fixtures 15550-15553, twins 15600-15603.

`linParamSys.` (`Ops/LinParamSysOps.lean`). `A` is an interval matrix `{"inf","sup"}`, a plain matrix is the point
interval; only `reachZono` reads a matrix zonotope. `B` is likewise optional, and so is `c`:

| op | fields | float definition |
|---|---|---|
| `reach` | `A`, `B`, `c`, `X0`, `U`, `tStart`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder` | `LinParamSys.reachFloat`, with `B`, `c` or `U` `.reachFloatInput`: window `k` from the first by `[e^{[A] t_k}]` (not CORA's `post`), the Taylor order raised until admissible; `timeInterval`; `tFinal` rounded up to a whole number of steps from `tStart` (`Reach.horizon`) |
| `reachZono` | `A` (a matrix zonotope `c`, `G` a list of ONE generator, of any number for `varying`, `E`), `B` (a matrix), `c` (optional), `X0`, `U`, `tStart`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `type` (`constant`, the default, or `varying`), `box`, `boxSteps` | `LinParamSys.reachZonoFloat`, proved an enclosure of every run with a constant parameter at every sound dtype (`LinParamSys.reachZonoFloat_outer`). `e^{A dt}` and the correction by the powers of the one parameter (`MatExp.expmOneParam`, `MatExp.oneParamPowerBoxes`), then window by window as CORA's `post`. In states balanced by powers of two where these admit `timeStep` at a lower order; `timeInterval` and `timePoint`, the sets at the ends of the steps. `varying`, `box`: below the table; fixtures 15700 to 15703 the sampled brake |
| `inputSeries` | `B` (optional), `c`, `U`, `uTrans`, `r`, `order`, `A` (matrix zonotope, one generator), `taylorTerms` | `LinParamSys.inputSeriesOneParamFloat`; replies `Z`, `trans`, `correction`, `F`; every dtype |
| `inputSeriesVarying` | as `inputSeries`, `A` with any number of generators, `intermediateTerms` | `LinParamSys.inputSeriesVaryingFloat` for time-varying parameters (`mem_inputSeriesVaryingFloat`): the powers of `r A` as matrix zonotopes up to `intermediateTerms`, then interval matrices. Same reply, every dtype; fixtures 19040 to 19042 |
| `inputSeriesConst` | as `inputSeriesVarying` | `LinParamSys.inputSeriesConstFloat` for constant parameters, any number of them (`mem_inputSeriesConstFloat`): the square keeps the products of the parameters; `2 <= intermediateTerms < taylorTerms` for several. Fixtures 32100 to 32102, at `nearest` 32200, 32201 |
| `reachConst` | `A` (matrix zonotope), `B`, `c`, `X0`, `U` (with the origin), `uTrans`, `tFinal`, `timeStep`, `taylorTerms`, `intermediateTerms`, `zonotopeOrder` | `LinParamSys.reachConstFloat`, CORA's `initReach` and `post` for constant parameters (`reachConstFloat_outer`); `timeInterval`, `timePoint`. `Ops/ParamStepOps.lean`; fixtures 32103 to 32105, 32203 |
| `initReachInputDependence` | `A`, `uConst` (one generator per generator of `A`), `V`, `R`, the step and the orders as above | `LinParamSys.initReachInputDependenceFloat` (`initReachInputDependenceFloat_outer`), the step whose constant input shares the parameters. `Ops/ParamStepOps.lean`; fixtures 32106, 32107, 32206 |
| `inputSeriesSupplied` | `B` (optional), `c`, `U`, `uTrans`, `r`, `order`, `zonoPowers`, `intPowers`, `rem`, `normA` | `inputSeriesFloat` and `tieFloat` on a supplied series; same reply; unguaranteed dtypes only |

`reachZono`. With `type` `varying`: `LinParamSys.reachZonoVaryingFloat`, for parameters that change at any time (`reachZonoVaryingFloat_outer`): `e^{A dt}` as a matrix zonotope whose orders are independent (`MatExp.expMatZonoEnclosure`), the inputs of every window as one time-varying set. With `box` (an interval) and `boxSteps` `LinParamSys.reachZonoUnboundedFloat`: a second run from the box over the horizon and `boxSteps` steps more; an error unless `X0` and the set after `boxSteps` steps lie in the box; `later`, its windows after the horizon, hold every later state (`reachZonoUnboundedFloat_outer`)

`nonlinParamSys.step` (`Ops/ParamStepOps.lean`): one step of `NonlinParamSys.paramStepFloat` for constant parameters
(`dynModelFloat_paramStepFloat_outer`, no hypothesis on the trees). `n`, `m`, `f`, `p` as for `nonlinearSys.`, the last `q` of the `m`
inputs being the parameters; `R`, `U` (optional, the other inputs), `P` (interval), `timeStep`, `taylorTerms`,
`intermediateTerms`, `enlarge`, `fuel`, `error` (the first guess, default 0), `zonotopeOrder` (optional: the sets are reduced to it).
Replies `timeInterval`, `timePoint`, `error`. Fixtures 32108 to 32110, at `nearest` 32208, 32209.
`nonlinParamSys.linearize` (`n`, `m`, `q`, `f`, `p`, `R`, `U`, `P`, `timeStep`) replies the linearization that step takes,
`NonlinParamSys.linearizeParamFloat` (`linearizeParamFloat_mem`): `xs`, the matrix zonotopes `A` of `[∂f/∂x f]` and `B` of `∂f/∂u`.
Fixtures 32111, 32112, at `nearest` 32211.

`nonlinearSys.` (`Ops/NonlinearSysOps.lean`). The dynamics are a tree in the request, `f`, a list of `n`
trees. A leaf is `{"x":i}`, `{"u":j}` or `{"const":scalar}`; an operation is `{"op":name,"args":[...]}` with
`name` one of `add`, `sub`, `mul`, `div` (two arguments), `neg`, `sin`, `cos`, `exp`, `sqrt`, `log`, `atan`,
`tan` (one) and `pow` (one argument, plus an integer `"exponent"`, negative allowed).

The tree is evaluated over boxes by the interval natural extension and differentiated symbolically, which
gives the `FloatHessModel` (`f`, `jacX`, `jacU`, `hess`) of `NonlinearSys.dynModelFloat`. That this model
encloses the field, the hypothesis of `linReachFloat_outer`, is proved for every tree
(`dynModelFloat_encloses`), on the boxes its check `dom` accepts.

**The domain check.** `dom(X, U)` evaluates every tree of the field, of its first and of its second
derivatives on the box and accepts it where every operation is certified smooth (`DynExpr.isRegularCheck`):

- `div`, and `pow` with a negative exponent: the box of the divisor, or of the positive power, excludes 0;
- `sqrt`, `log`: the lower end of the argument is above 0;
- `tan`: the range is certified free of poles (one sign of the cosine at both ends, shorter than pi);
- `exp`: the dtype has its own (the series of the sound dtypes is sound only up to `2^p/2`);
- the coefficients the derivatives write (`2`, `|exponent|`) are held exactly by the dtype.

An algorithm asks it before it uses an enclosure, and fails where it is false:

- the region form (`linReach`, `reach`): on the candidate region and its first Picard image, times the box of `U`;
- every form, `domHull`: at the expansion point `(xs, center(U))`, and on the box of the step's states joined
  with `xs` times the box of `U` joined with its center. Those states are the region, or in an error loop the
  `Rmax` of every pass, asked before its remainder is computed. A pass of an adaptive op that fails is
  repeated at half the step size, as one that does not converge.

A box that only tunes (the field at the center of `R`, the tensor order and the orders `q_i`) is not asked:
no guarantee reads it. The check is part of the algorithm, so it runs at `nearest` too. Without a failed check
the floats are the ones of the unchecked algorithm. The error of a failed run says that a box may have left
the domain, or that the start set already does.

`reach`, `linReach`, `linReachPoly`, `reachAdaptive`, `linReachAdaptive` and `linReachAdaptivePass` serve
every dtype (`dynModelFloat_reachAlgFloat_outer` and its siblings, no hypothesis on the trees). The other ops
are served at `nearest` only (`DtypeOps.requireUnguaranteed`). `scripts/check-axioms.lean` fails when a
handler that builds a model neither refuses the guaranteed dtypes nor runs algorithms with such a theorem.

The elementary functions are CORALean's interval definitions, tuned by `p`; their cost grows with `p` and the
tree depth, and is high at the sound dtypes.

| op | fields | float definition |
|---|---|---|
| `nonlinearSys.reach` | `n`, `m`, `f`, `p`, `X0`, `U` (zonotope of the inputs, optional), `tStart`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `alg` (`lin`, `poly`), `errorOrder` (`poly`), `linearStep` (below), `errorBound` (below) | `NonlinearSys.FloatHessModel.reachAlgFloat`, at `errorBound: "loop"` `reachLoopFloat`; `timeInterval`, the windows `R(tau_k)`; `tFinal` rounded up to a whole number of steps from `tStart` (`Reach.horizon`) |
| `nonlinearSys.linReach` | as `reach` with `R` in place of `X0`, `tStart`, `tFinal`, and `abstrerr` (below) | `FloatHessModel.linReachFloat`, one step: the region check, the linearization at the centre, the Hessian remainder over the region; `timeInterval`, `timePoint`. At `errorBound: "loop"` `linReachLoopFloat`, with `abstrerr` besides |
| `nonlinearSys.reachAdaptive` | `n`, `m`, `f`, `p`, `R0`, `U`, `maxSteps`, `sets`, and the options below | `FloatHessModel.reachAdaptiveFloat`, CORA's `lin-adaptive` repaired; `steps`, `tensorOrders`, `t`, the last `timePoint`, every `timeInterval` when `sets` is true |
| `nonlinearSys.linReachAdaptive` | as `reachAdaptive` with the state `R`, `i`, `t`, `timeStep`, `finitehorizon`, `varphi`, `errAdmHorizon`, `errAdmDeltatopt`, `tensorOrder`, `orders` (`null` for `Inf`), `minorder`, `zeroWidthDim`, `kappaDeltat`, `kappaAbstrerr`, `steps` (latest first); absent fields as `linReachAdaptiveInit` sets them | `FloatHessModel.linReachAdaptiveFloat`, one step with its tuning; the state after it, sets unreduced |
| `nonlinearSys.linReachAdaptivePass` | `n`, `m`, `f`, `p`, `U`, `R`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `tensorOrder`, `errorAdm`, `redFactor`, `enlarge`, `fuel`, `linearStep` | `FloatHessModel.linReachAdaptivePassFloat`, one pass of the error loop; `timeInterval`, `timePoint`, `A`, `xs`, `Rmax`, `trueError`, `abstrerr`, `Gzero` |
| `nonlinearSys.reachPolyAdaptive` | `n`, `m`, `f`, `p`, `R0` (a polynomial zonotope), `U`, `maxSteps`, `sets`, the options below and `dHused`, `thirdOrderEmpty`, `maxDepGenOrder`, `maxPolyZonoRatio` | `FloatHessModel.reachPolyAdaptiveFloat`, CORA's `poly-adaptive` repaired; `steps`, `t`, the last `timePoint`, every `timeInterval` when `sets` is true |
| `nonlinearSys.linReachPolyAdaptive` | as `reachPolyAdaptive` with the state `R` (polynomial zonotope), `i`, `t`, `timeStep`, `finitehorizon`, `varphi`, `errAdmHorizon`, `errAdmDeltatopt`, `orders`, `minorder`, `zeroWidthDim`, `steps` | `FloatHessModel.linReachPolyAdaptiveFloat`, one step with its tuning; the state after it, sets unreduced |
| `nonlinearSys.linReachPolyAdaptivePass` | `n`, `m`, `f`, `p`, `U`, `R` (polynomial zonotope), `timeStep`, `taylorTerms`, `zonotopeOrder`, `errorAdm`, `redFactor`, `enlarge`, `fuel` | `FloatHessModel.linReachPolyAdaptivePassFloat`, one pass of the error loop; `timeInterval`, `timePoint`, `A`, `xs`, `trueError`, `abstrerr`, `Gzero` |
| `nonlinearSys.linReachPoly` | `n`, `m`, `f`, `p`, `U`, `R` (polynomial zonotope, with `id`), `timeStep`, `taylorTerms`, `zonotopeOrder`, `abstrerr`, `enlarge`, `fuel`, `maxError`, `reduce`, `tensorOrder` (2, the default, or 3 with `errorOrder` and `intermediateOrder`) | `FloatHessModel.linReachPolyLoopFloat`, one step of `lin` from a polynomial zonotope; at `reduce: true` the sets `post` leaves, reduced to `zonotopeOrder` (`linReachPolyFloat`); `timeInterval`, `timePoint` (with `id`), `abstrerr` |
| `nonlinearSys.reachPoly` | `n`, `m`, `f`, `p`, `U`, `X0` (polynomial zonotope, with `id`), `steps`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `enlarge`, `fuel`, `maxError`, `tensorOrder`, `errorOrder`, `intermediateOrder` as `nonlinearSys.linReachPoly` | `FloatHessModel.reachPolyStepsFloat` (`reachPolyStepsFloat_outer`), CORA.cpp's loop of fixed steps (fixtures 18753, 18754): the first from `X0` at error zero and not reduced, every later one from the end set and error before it, reduced; `steps`, per step `timeInterval`, `timePoint` (with `id`), `abstrerr` |
| `nonlinearSys.abstrErrAdaptive` | `n`, `m`, `f`, `p`, `U`, `xs`, `Rmax`, `tensorOrder`, `redFactor` | `FloatHessModel.abstrErrAdaptiveFloat`, the Hessian over the box of `Rmax` joined with `xs`; `VerrorDyn`, `trueError` |
| `nonlinearSys.ordersAdaptive` | `n`, `m`, `f`, `p`, `U`, `A`, `xs`, `zeroWidthDim`, `Gzero` | `NonlinearSys.adaptiveOrdersFloat`; `orders` |
| `nonlinearSys.polyWindow` | `n`, `A`, `timeStep`, `taylorTerms`, `redFactor`, `p`, `V` (zonotope), `X0` (polynomial zonotope), `Vs` (polynomial zonotope, optional) | `LinearSys.polyWindowFloat` of `ẋ = Ax + u`, `u ∈ V` (CORA.cpp's `priv_poly_window`), and `polyPointFloat` with `Vs`; `timeInterval`, `diff`, `timePoint`; `timeStep` must be positive |
| `nonlinearSys.thirdOrder` | `n`, `m`, `f`, `p`, `X`, `U` (boxes) | `T`: per component the ranges of its third derivatives over `X × U` for the variables `j ≤ k ≤ l` of `(x, u)`, the last fastest, `null` where a tree is not smooth (`DynExpr.thirdEncloseFloat`, `thirdEncloseFloat_mem`: the range holds the derivative in every order of the variables); every dtype; fixtures 15612, 15613 |
| `nonlinearSys.optimalDeltatAdaptive` | `p`, `decrFactor`, `redFactor`, `rR`, `rerr1`, `deltat`, `varphimin`, `zetaP` | `NonlinearSys.optimalDeltatAdaptiveFloat`; `value` |
| `nonlinearSys.varphiTotalAdaptive` | `p`, `varphi`, `varphiLim`, `prev`, `curr`, `decrFactor` | `NonlinearSys.varphiTotalFloat`; `value` |
| `nonlinearSys.varphiEstAdaptive` | `n`, `p`, `horizon`, `deltat`, `abstrerrH`, `abstrerr`, `decrFactor`, `mask`, `minorder`, `varphiTol`, `varphiStep`, `fuel` | `NonlinearSys.varphiEstFloat`; `value` |

`errorBound` (of `nonlinearSys.reach` and `nonlinearSys.linReach`, `alg: lin` only) is `region`, the
default, or `loop`, CORA's `while perfIndCurr > 1 && perfInd <= 1` of `linReach.m` (`FloatHessModel.linReachLoopFloat`).
`loop` takes `enlarge` (CORA's `1.1`), `fuel` (default 10000, the loop's iteration bound), `maxError` (a vector,
absent: none) and, of `linReach`, `abstrerr` (the last step's error, default zero: the first step's `Rstart.error`),
and `linReach` also answers `abstrerr`, the `trueError` the next step starts from. `reach` carries it from step to
step (`reachLoopFloat`). Its evaluation order, one named step per line of CORA:
1. `xs = linPointFloat(Δt, R, U).1`, `us = U.c`, `A, B = linearizeFloat(xs, us)`, `f0 = f([xs], [us])`
   (point boxes) and `Vbase = zonotope(f0) ⊞ B · recenter(U)`;
2. each pass applies `applied = enlarge · abstrerr` (`mulUp`, entrywise) as `Verror = zonotope([-applied, applied])`
   and runs `oneStepFloat(A, xs, Vbase ⊞ Verror, R)` (the `linearStep` of the request): `Rmax` is its time-interval
   set, already shifted back by `xs` (CORA's `Rti + RallError`); the step failing fails the op;
3. `Ω = interval(Rmax)`, `X = [min(Ω.inf, xs), max(Ω.sup, xs)]`, `U' = [min(Ub.inf, us), max(Ub.sup, us)]` with
   `Ub = interval(U)`, `VerrorDyn = zonotope(hessRemainder(A, B, xs, us, X, U'))` (the Lagrange remainder over `X × U'`,
   `priv_abstrerr_lin`) and `trueError = max(|inf|, |sup|)` of `interval(VerrorDyn)`;
4. with `maxError`, a `trueError_i > maxError_i` fails the op (`perfInd > 1`, where CORA splits). Otherwise
   `trueError_i ≤ applied_i` for every `i` accepts (a comparison of the floats, not of `trueError ./ applied`).
   If not, the pass repeats with `abstrerr = trueError`, and `fuel` passes without acceptance fail the op;
5. the sets are `oneStepFloat(A, xs, Vbase ⊞ VerrorDyn, R)`: `timeInterval`, `timePoint`; `abstrerr = trueError`.

The soundness theorems are `Encloses.linReachLoopFloat_outer` and `reachLoopFloat_outer`, on `Encloses` alone
(`IsTrajectory.mem_of_fixedPoint`).

`nonlinearSys.linReachPoly` is the loop of `linReachLoopFloat` with the start set a polynomial zonotope, `lin` only,
at the closed-form linear step (`LinearSys.polyOneStepClosedFormFloat`, from `[e^{AΔt}]`, `[F]`, `[G]` and the
input solutions of `oneStepClosedFormFloat`). Its evaluation order, one named step per line of CORA's `linReach`:
1. `xs = linPointFloat(Δt, center(R), U).1` (the centre of `R` as a generator-free zonotope), `us`, `A`, `B`, `f0`,
   `Vbase` as above, and `Rdelta = R + (-xs)` (`PolyZonotope.plus` of a point);
2. `Htp = [e^{AΔt}] Rdelta + Pu`: the interval matrix times the dependent part, its width as independent
   generators (`PolyZonotope.mtimesIntervalMat`), `Pu` the solution of the constant input `V.c`.
   `Hti = enclose(Rdelta, Htp) + [F] Rdelta`: CORA's `enclose` (`encloseShared`, the second constructor pass in
   `hashedColumnOrder`, the new factor `max(id) + 1`), summed block-diagonally with `[F] Rdelta` (its factors
   get the identifiers above). `Rtp = Htp + PU` and `Rti = (Hti + PU) + [G] u`, `PU` the solution of `V - V.c`,
   all added as independent generators;
3. each pass of the loop applies `applied = enlarge · abstrerr` as `Verror` in `V = Vbase ⊞ Verror`, and the
   Hessian is read over `X = [min, max](interval(zonotope(Rti + xs)), xs)` with `zonotope(·) =
   PolyZonotope.zonotopeFold`, CORA's order (a constant column whole into the centre, an even one halved);
   at `tensorOrder: 3` the error is `FloatHessModel.abstrErrLinFloat 3` instead, below;
4. accept, fail and `maxError` as above; the sets are the step with `V = Vbase ⊞ VerrorDyn`, shifted back by `xs`;
5. at `reduce: true` both sets go through `PolyZonotope.reduceCora` at order `zonotopeOrder` (`post`).
The identifiers of `Rti` are those of `R`, then the new factor, then those of `R` shifted above it; those of
`Rtp` are `R`'s; a reduction keeps the factors the kept dependent generators read. `Encloses.linReachPolyLoopFloat_outer`
and `linReachPolyFloat_outer` are the soundness theorems, under `Encloses` alone, as `linReachLoopFloat_outer`; the
enclosure keeps the factors (`encloseShared_outer`, second conjunct). `check_sound.py` integrates the system from points of `R` by RK4
in 60 digits and checks both hulls (`check_pz_lin_reach`).

At `tensorOrder: 3` `VerrorDyn` is, with `Z0 = zonotope(Rmax)` in absolute coordinates and `X`, `U'` its box and that of
`U` joined with `xs`, `us`:
1. `Rred = reduce(Z0 + (-xs), errorOrder)` (Girard) and `Z = Rred x (U - us)` (`Zonotope.cartProd`);
2. `H` the midpoint of the Hessian enclosure at `(xs, us)`; `errorSec = quadMapTriFiltered(H / 2, Z)`;
3. `rest` the box of `0.5 dz' |H(X x U') - H| dz` with the slope terms of `A`, `B`, as at tensor order 2 with the
   Hessian enclosure shifted by `-H`;
4. `VerrorDyn = reduce(errorSec + rest, intermediateOrder)` (Girard).
The third-order term is thus bounded by the Hessian's variation, factor `1/2`, and not by CORA's third derivatives,
factor `1/6`: up to three times wider in this term alone, and no third derivative is evaluated.

The adaptive options are `tStart`, `tFinal`, `taylorTerms`, `zonotopeOrder`, `redFactor`,
`decrFactor`, `zetaphi` (three entries), `zetaK`, `initFactor`, `enlarge`, `horizonTol`, `zeroTol`,
`varphiTol`, `varphiStep`, `endTol`, `abortRatio`, `fuel` and `linearStep`; absent ones are CORA's
defaults, its doubles read as exact dyadics. `linearStep` (also of `nonlinearSys.linReach`) is `reachFloatInput`, the default, or `closedForm`.
`reachFloatInput` is one step of `LinearSys.reachFloatInput` of the linearized system
(`NonlinearSys.oneStepFloat`). `closedForm` is `LinearSys.oneStepClosedFormFloat` (CORA's closed
form above) from `R - x✱` at the order `max 2 taylorTerms`.
Its constant input is `ũ = V.c`, the center of the step's input set `V`, and its input set is
`V - ũ` (`Recenter`), the split `reachFloatInput` makes; both sets are shifted back by `x✱`, `Rti`
being `R(τ)` and `Rtp` being `R(t_{k+1})`.
It needs `Δt > 0` (`ltStrict zero Δt`), else the step fails as `reachFloatInput` does for a step count of zero.
The soundness theorem is `oneStepFloat_outer`
at either `step`. Their soundness theorems (`Encloses.reachAdaptiveFloat_outer`,
`linReachAdaptiveFloat_outer`, `linReachAdaptivePassFloat_outer`) take `Encloses` alone: CORA's fixed-point argument is proved
(`Encloses.mem_of_fixedPoint`).

A polynomial zonotope is `{"c","G","GI","Exp","E"}`: `G` the dependent (`n x h`) and `GI` the
independent (`n x q`, optional) generators, `Exp` the exponent matrix (`{"rows":p,"cols":h,"data"}`
of integers, default the identity), `E` the error box. The poly-adaptive defaults are CORA's for
`'poly'`: `redFactor` 0.0001, `zetaphi` [0.80; 0.75; 0.63], `dHused` 0.3, `maxDepGenOrder` 50,
`maxPolyZonoRatio` 0.05. Evaluation order a C++ port follows: `reachPolyAdaptiveFloat` is, per step,
the restructure test on `R`, one `linReachPolyAdaptiveFloat` (its passes in
`linReachPolyAdaptivePassFloat`: `Rdelta`, the static error `precompStatErrorAdaptiveFloat`, the error loop of
`step_abstrErrLoopPolyAdaptive` on `polyWindowFloat`'s differences, then `polyWindowFloat` and
`polyPointFloat`), and the reductions `reduceAdaptive`, `aux_reduceOnlyDep`.

The three ops serve every dtype. Their theorems are `dynModelFloat_linReachPolyAdaptivePassFloat_outer`,
`dynModelFloat_linReachPolyAdaptiveFloat_outer` and `dynModelFloat_reachPolyAdaptiveFloat_outer`: every run of
the system the trees denote, under any input in `U` that varies in time, is in each step's `timeInterval` over
its window and in its `timePoint` at its end. Nothing is assumed of the options or of the state. Fixtures
12905–12909 (guaranteed), 3150, 3151, 3160, 3161, 3201, 12514 and 12957–12959 (`nearest`).

The two errors of a pass, in the order they are evaluated, with `rf = sqrtUp p redFactor`, `H` the centers of
the Hessian boxes at `(xs, us)` (`hessCenterTable`) and `zonotope(·) = PolyZonotope.zonotopeFold` (a constant column
whole into the center, an even one halved, its shift in the center):

1. **Static error** (`precompStatErrorAdaptiveFloat`), once per pass. `Rred = reduceAdaptive_P(Rdelta, rf)`;
   `Qx(i) = ½ H(i)` on the state block `n x n`; `Vstat = reduceAdaptive_P(quadMap(Qx, Rred), rf)`. The start set
   alone enters: `Vstat` is constant over the step, and an input is not. `Zdelta` is
   `reduceAdaptive_Z(zonotope(Rdelta), rf)` with `m` zero rows appended (no generator, no center of the input).
2. **Dynamic error** (`abstrErrPolyAdaptiveFloat`), once per round. `Zdiff` is the Cartesian product of
   `reduceAdaptive_Z(zonotope(Rdiff), rf)` and `U - U.c`; `Q = ½ H` on the joint block. Then
   `Z2 = (quadMap(Zdelta, Zdiff, Q) ⊞ quadMap(Zdiff, Zdelta, Q)) ⊞ quadMap(Zdiff, Q)`, each a zonotope quadratic
   map with CORA's `nonzeroFilter` (`quadMapMixed`, `quadMapTriFiltered`), so the products with the input are here,
   and `VerrorDyn = reduceAdaptive_Z(Z2 ⊞ zonotope(rest), rf)`, `rest` the box `hessRemainder` of `H(X, U') - H`.
3. `trueError = normMag(interval(VerrorDyn ⊞ zonotope(Vstat)))`.

The linear step of the passes (`LinearSys.polyWindowFloat`, `polyPointFloat`) in the order the float
definition evaluates it. `ζ` is the pass's `redFactor` (CORA's `zeta_z`) and `p` its square root
precision. A port that follows this order is bit-exact in the `nearest` dtype.

* **Merging.** `PolyZonotope.reduceAdaptive` ends in `compactGens`. The dependent columns of equal
  exponent column are added into the column of least index, as a masked sum over the columns in
  index order. The exponent columns and the factors keep their positions. No factor and no zero column
  is dropped, and a column with all exponents `0` stays a generator, not folded into the center.
  `polyPointFloat` follows `exactPlusAlign` by `compactGens`, and `aux_reduceOnlyDep` ends in
  `compactGens` after its `reduceBy`. Nothing else merges.
* **`polyWindowFloat(A, Δt, η, ζ, p, V, X₀)`.** `η'` is `reachOrderFloat Δt Δt η`, none if there is
  none. `ũ` is the stored center of `V`, and `Ũ` is `V` at center `0`. The varying input is not boxed (the box cap `Ũb = reduce Ũ 1` of !918 is gone: it widened W01's x4 by 2.5 % at t = 3 against CORA, and the generators it capped are kept in check by the reductions at `ζ`), nor is the segment `seg`.
  1. `seg` is `linComb({0}, {ũ})`, the zonotope of `[0, ũ]`. The interval matrices are
     `s = halvingsFloat Δt` (none if there is none), `eA = expSquaringFloat Δt Δt 16 s`, `eAI = eA + (-I)` and `F = intervalCorrectionMatrix` at `η'`.
  2. `PuR = reduceAdaptive_Z(inputSolutionFloat η' seg, ζ, p)` and
     `PU = reduceAdaptive_Z(inputSolutionFloat η' Ũ, ζ, p)`. `inputSolutionFloat` is the zonotope sum,
     from the term `i = 0` up, of `intervalInputTerm i` applied to the set, then the remainder matrix
     applied to it. The terms stay apart because the input varies in time.
  3. `FX = F X₀`, `hom = reduceAdaptive_P(linComb(X₀, eA X₀) ⊞ FX, ζ, p)` and
     `dhom = reduceAdaptive_P(linComb({0}, eAI X₀) ⊞ FX, ζ, p)`. A product of an interval matrix with
     a polynomial zonotope is `mtimesIntervalMat`.
  4. The window is `(hom ⊞ PuR) ⊞ PU` and the differences are `dhom ⊞ (PuR ⊞ PU)`. `PuR` and `PU` are
     added as independent generators (`ofIndep`), and `PuR ⊞ PU` is the zonotope sum.
* **`polyPointFloat(A, Δt, η, ζ, p, V, X₀, Vs)`.** `Vt = V ⊞ indepZonotope(Vs)`, `ũ` is its stored
  center and `Ũ = Vt - ũ`. `Pu = adaptiveIntegral(A, Δt, η') ũ` is the interval matrix
  `[∫₀^Δt e^{As} ds]` of `errorSolution_adaptive` applied to the point `ũ`.
  `PU = reduceAdaptive_Z(inputSolutionFloat η' Ũ, ζ, p)`, `s = halvingsFloat Δt`, `eA' = reduceAdaptive_P(expSquaringFloat Δt Δt 16 s · X₀, ζ, p)` and
  `Ps = adaptiveIntegral(A, Δt, η') depPart(Vs)`. The end set is
  `(compactGens(exactPlusAlign(eA', Ps)) ⊞ Pu) ⊞ PU`, with `Pu` and `PU` as independent generators.
* **Where it departs from a port of CORA.** The reductions at `ζ` and the merging are CORA's
  (`initReach_adaptive`, `exactPlus`, `compact`). The enclosure `eA` of `e^{AΔt}` is the tight `expSquaringFloat` of !913 at order 16 with `halvingsFloat` halvings, an interval matrix of very small width; `mtimesIntervalMat` still adds a box generator per coordinate for it.
* **Why `PuR` and `PU` stay term by term.** A summed series matrix applied to a set bounds only a
  constant input. The input of `PU` varies in time, and `PuR` covers the constant `ũ` at every time
  `t` of the step, not only at `Δt`. So only `Pu` and `Ps`, which are taken at the end of the step,
  use the summed matrix. CORA's `particularSolution_timeVarying` is a term by term sum as well.
  `third_order_empty` is the option `thirdOrderEmpty` and stays a field of the request.

`specification.` (`Ops/SpecificationOps.lean`):

| op | fields | float definition |
|---|---|---|
| `check` | `kind` (`safeSet`, `unsafeSet`, `invariant`), `set` (a box `{"inf","sup"}` or a halfspace polytope `{"A","b",...}`), `I` (box) or `Z` (zonotope), against a polytope also `pZ`, `cPZ`, `cZ`, `zB`, `C` (capsule), `E` (ellipsoid) or `V` (vertex polytope, `{"V"}`) | `Specification.check` of `{set, kind}` against the set, through the support bounds of its class (`containsPolytope…`, `isDisjointPolytope…`), `pZ` and `cPZ` by `PolyZonotope.zonotopeEven`, the generators of even exponents halved; a `cZ` is also separated by several rows together, by the checked weights of a linear program; `value`, `true` proves the set contained (`safeSet`, `invariant`) or disjoint from the specification's set (`unsafeSet`) |
| `dockingPolytope` | `N` (sides, at most 4096), `n` (mean motion, a scalar), `p`, `k` (tuning of the enclosures and the square root; ignored at `nearest`) | `dockingPolytopeFloat`: a polytope `P` in `(sx, sy, vx, vy)` inside the ARCH-COMP 2026 Docking safe set `‖v‖₂ ≤ 0.2 + 2n ‖s‖₂` (`dockingPolytopeFloat_subset_safe`); see below |

`stl.` (`Ops/StlOps.lean`) serves CORALean's definitions of CORA's `@stl` operations on
`STL.Tree 𝕋 𝕋 n` (Specification/STL/Operations/). Every request names `n`, the number of
variables. An expression is `{"x":i}` (0-based; CORA's `x<i+1>`), `{"const":s}`,
`{"op":"add"|"sub"|"mul","args":[a,b]}` or `{"op":"pow","args":[a],"exponent":k}`. A formula is
`{"op":"true"|"false"}`, `{"op":"<"|"<="|">"|">=","args":[e1,e2]}`, `{"op":"not","args":[φ]}`,
`{"op":"and"|"or","args":[φ,ψ]}`, `{"op":"until"|"release","from","to","args":[φ,ψ]}`,
`{"op":"finally"|"globally","from","to","args":[φ]}` or `{"op":"next","from","args":[φ]}`. The
windows are closed. A formula reply is `phi`, a list of formulas is `list`, an expression is `e`.

| op | fields | float definition |
|---|---|---|
| `stl` | `value` (true, false) or `n` | `.tt`/`.ff` as `phi`, or the `n` variables as `vars` |
| `not`, `and`, `or`, `implies` | `phi`, `psi` (not for `not`) | the node; `implies` is `STL.Tree.implies`, `~φ \| ψ` |
| `until`, `release`, `finally`, `globally`, `next` | `phi`, `psi` (until, release), `from`, `to` (not for next) | the node |
| `lt`, `le`, `gt`, `ge` | `e1`, `e2` | `STL.Tree.compare`: a number stays on the right, one on the left swaps the sides, else `e1 - e2 op 0` |
| `plus`, `minus`, `times`, `power` | `e1`, `e2` (power: `e1`, `k`) | `STL.Expr.plus`, `minus`, `times`, `power` |
| `desugar`, `negationNormalForm`, `eliminateTrueFalse`, `combineNext` | `phi` | `STL.Tree.desugar`, `negationNormalForm`, `eliminateTrueFalse`, `combineNextFloat` |
| `conjunctiveNormalForm`, `disjunctiveNormalForm` | `phi`, `nnf` (false) | `STL.Tree.conjunctiveNormalForm`, `disjunctiveNormalForm`: CORA's `aux_rewrite` passes until none distributes |
| `assignIdentifiers` | `phi` | `STL.Tree.assignIdentifiers`: the numbered parts as `list` (the tree has no identifier field) |
| `getClauses` | `phi`, `type` (`cnf`, `dnf`) | `STL.Tree.getClauses` as `list` |
| `getVariables` | `phi` | `STL.Tree.getVariables`, the indices ascending as `vars` |
| `isPredicate`, `isLinearPredicate` | `phi` | `value` |
| `maximumTime`, `minimumTime` | `phi` | `maximumTimeFloat`, `minimumTimeFloat` (sums rounded up, down) as `value` |
| `isequal` | `phi`, `psi` | CORA's `isequal` in CORA.cpp's order: `&`, `\|`, `+`, `*` commute, numbers and windows by value; `value` |
| `getTimes` | `phi` | `STL.Tree.getTimesFloat` on the formula `assignIdentifiers` numbers: per identifier `timeInt` (windows) and `timePoint` (points), one entry in one of them |
| `modelCheckTrace` | `phi`, `x` (`m × n`), `t` (`m × 1`), `tol` | CORA.cpp's `model_check_trace` at `nearest` only; `value` |
| `in` | one of `I` (box), `P` (`A`, `b`, `Ae`, `be`), `Z` with `p`, `zB` with `p` | `STL.Tree.inFloat` on the conversion to a polytope; `phi` |
| `convert2set` | `phi` | `STL.Tree.convert2setFloat` of a linear predicate at `nearest` only; `P`; CORA.cpp's level set of a nonlinear one is not served |
| `consistentTimeStep`, `sampledTime`, `stl2rtl` | `phi`, `dt`, `tol`; `nnf` (true), `isSampled` (false) | `scaleTimeFloat tol dt dt`, `sampledTimeFloat`, `stl2rtlFloat` at `nearest` only; `phi`, or the RTL formula `psi` and its `clauses` |

`stlInterval.` (`Ops/StlIntervalOps.lean`) serves the float operations of CORA's `@stlInterval`
(Specification/STLInterval/Operations/). An interval is `{"lb","ub","lc","rc"}` (`ub` may be
`"inf"`; `lc`, `rc` default to true) or `{"empty":true}`; a reply prints it as `I`.

| op | fields | float definition |
|---|---|---|
| `stlInterval` | `lb`, `ub`, `lc`, `rc` | `stlIntervalBounds`; a negative `lb` is CORA's constructor error |
| `empty`, `isemptyobject`, `dim` | `n` (1), `I`, `I` | `.empty`; `value` |
| `infimum`, `supremum` | `I` | `value` (a scalar, `"inf"`, or `"nan"` for the empty interval) and `closed` |
| `interval` | `I` | the box `K` of the bounds (`[1, 0]` for the empty interval) |
| `leftClosure`, `rightClosure`, `toLeft`, `toRight` | `I` | the same names; `toLeft`/`toRight` of the empty interval are an error (CORA:emptySet) |
| `and` | `I`, `J` | `STLInterval.and_` |
| `plus`, `minus` | `I` and one of `J` (interval), `c` (number), `K` (one-dimensional box) | `plus`, `plusNum`, `plusInterval`; `minus`, `minusNum`, `minusInterval`; the lower bound rounded down, the upper one up |
| `minkDiff` | `I`, `J`, `type` (`exact`, `inner`) | `STLInterval.minkDiff` |
| `contains` | `I`, `J` or `t`, `tol` (0) | `containsFloat`; for a number `t` the exact decision of `containsPoint` |
| `isequal`, `representsa` | `I`, `J` or `type`, `tol` (0) | `isequalFloat`, `representsaFloat` |

The STL ops beside CORALean's definitions (batch spec-1):

* `isequal` and `modelCheckTrace` have no definition in Specification/STL/; the oracle follows
  CORA.cpp's code in its order. `isequal` is CORA's `isequal.m`; a power also
  compares its exponent.
* `getTimes` runs on the formula as `assignIdentifiers` numbers it: each part that is not
  temporal is the next identifier and records the time it is looked at. `&` and `|` pass the time
  on, `next` shifts it, and an operator with a window adds its window to it (`plusNum`, `plus`);
  the left operand of `until` and `release` has the window `[0, b]`, where CORA takes `[a, b]`.
  CORA.cpp's walk looks inside a temporal `~`, where CORA stops.
* `modelCheckTrace` evaluates the predicates at every sample. An integer power is the repeated
  product from `1`, reciprocal for a negative exponent, so no libm `pow` is involved. Then come
  CORA's `aux_until` index windows: a window is the samples `from <= t <= to`, sliding one sample
  per start; `next` starts at the first sample at or within `tol` of the shift. Release is false
  from the first sample at the end of its window on. Only a uniformly sampled trace is served:
  its steps must be within `2^-52` of each other. `nearest` only, because the comparisons decide
  on rounded values.
* `polytope2stl` (`n`, `A`, `b`, optional `Ae`, `be`; reply `phi`) writes the rows in CORA.cpp's
  order: `A x <= b`, then `Ae x <= be`, then `Ae x >= be`, where `STL.Tree.polytope2stl`
  interleaves the two halves of each equality. A term with coefficient 1 is the variable, one with
  0 is left out, a row without terms is the truth of `0 <= b`.
* `polytope2stl` and `in` are `STL.Tree.polytope2stlFloat` and `inFloat`; the sets reach the
  polytope by `Interval.hPolytope`, `Zonotope.hPolytopeFacets` and `ZonoBundle.hPolytopeAll`.
* `consistentTimeStep`, `sampledTime` and `stl2rtl` follow CORA.cpp's `priv_scale_time` and its
  `Rewriter` (without predicate tables); `tol` is CORA.cpp's `kStepMultiple`. `nearest` only:
  the windows in steps are rounded. A negated temporal formula left by `nnf = false` is refused.
* Not served: `robustness` (polytopes of the predicates, a quadratic program for the distance)
  and `disp` (decimal printing).

The truth values and the logic signals of CORA.cpp's PR #600 (`Ops/LogicOps.lean`,
`Ops/SignalOps.lean`, `Ops/FiniteSignalOps.lean`, wire format in `Ops/SignalCodec.lean`). A truth
value is CORA's code: Boolean `0`/`1`, Kleene `0..2` (false, unknown, true), four-valued `0..3`
(false, unknown, inconclusive, true). A signal over `[0, inf)` is CORA.cpp's
`{"timePoints", "values"}`, two values per time point (at it, and on the open interval after it),
minimal as CORA.cpp's constructor checks; a finite signal is `{"time", "value"}`. CORALean stores a
Kleene signal as two Boolean ones and a four-valued one as a Kleene one and a Boolean one: the
codec splits a wire signal by its value and reads a result back on the merged time points, made
minimal, so a reply is CORA.cpp's signal exactly when the values agree at every time.

| ops | fields | definition |
|---|---|---|
| `kleene.and`, `or`, `not`, `fromBool`; `fourValued.` the same and `fromKleene` | `a`, `b` | `Kleene.and`, `.or`, `.not`, `.fromBool`; `FourValued.and`, ..., `.fromKleene`; `value` |
| `pointSegmentSignal.`, `kleeneSignal.`, `fourValuedSignal.`: the constructor | `timePoints`, `values` | the codec's split, checked as CORA.cpp's constructor checks; `sig` |
| the same classes: `at` | `sig`, `t` | `PointSegmentSignal.at`, `KleeneSignal.at`, `FourValuedSignal.at`; `value` |
| `indicator`, `uniformSignal` | `I`, `val`, `default`, or `val` alone | `.indicator` (`uniformSignal` on the empty interval); `sig` |
| `set`, `not` | `sig`, `I`, `value`, or `sig` alone | `.set`, `.not`; `sig` |
| `and`, `or`, `combine` | `sigs`, and `operation` (`and`, `or`, `not`, Boolean also `xor`) | `.combine` (Boolean `and`/`or` as all/any), `KleeneSignal.and_`, `.or_`, the four-valued ones the same; `sig` |
| `findIntervals`, `isequal` | `sig`, `match` (default true), or `sig`, `other`, `tol` (0) | `.findIntervals` (`intervals`), `.eq` (`value`) |
| `pointSegmentSignal.findLast`, `allTrue`, `anyTrue`, `cutAtFirstFallingEdge` | `sig`, `match`; `I` (default `[0, inf)`) | `PointSegmentSignal.findLast` (`time`, `closed`), `.allTrue`, `.anyTrue` (an empty `I`: true, false), `.cutAtFirstFallingEdge` |
| `kleeneSignal.fromBoolSignal`, `toBoolSignal`, `fourValuedSignal.fromKleeneSignal`, `toKleeneSignal` | `sig`, and `mapUnknownTo` or `mapInconclusiveTo` (absent: CORA's `notDefined` where the value occurs) | the same names; `sig` |
| `fourValuedSignal.merge`, `conclusiveInterval` | `sig`, and `other` or `ignore` | the same names; `sig`, or `I` |
| `*.until` | `lhs`, `I`, `rhs` | `nearest`: CORA.cpp's order, `PointSegmentSignal.untilFloat` with `minus`, `KleeneSignal.untilCora`, `FourValuedSignal.untilCora` (both shifts rounded to nearest). Sound dtypes: `untilFloat` with `minusInward` (true only where the exact until is, `untilFloat_inner`), `KleeneSignal.untilFloat`, `FourValuedSignal.untilFloat` (a `True` or `False` is the exact one, `untilFloat_sound`) |
| `*.untilExact` | `lhs`, `I`, `rhs` | `PointSegmentSignal.untilExact`, `KleeneSignal.untilExact`, `FourValuedSignal.untilExact`: the same algorithm on the exact rationals of the time stamps, so nothing rounds and the reply is the until over the reals (`untilExact_exact`), at every dtype the same. The times of the reply are exact differences and need not be numbers of the dtype; fixtures 15734 to 15745 |
| `kleeneSignal.evaluate` | `phi` (`true`, `false`, `ap` with `name`, `not`, `and`, `or`, `until` with `I`), `signals` (finite Kleene signal per name) | `Formula.evaluateExact`: the formula on the signals over the exact rationals, at every dtype the same; `sig` with exact times (`evaluateExact_sound`); fixtures 41000, 41001 |
| `tentativeKleeneSignal.`: the constructor, `emptySignal`, `observe`, `setInvalid`, `getInterval`, `toFourValued` | `canBeTrue`, `canBeFalse` (Boolean signals); `I`; `value` (Kleene) | `TentativeKleeneSignal.*`; `canBeTrue`, `canBeFalse`, or the four-valued `sig` |
| `finiteSignal.`: the constructor, `at`, `not`, `and`, `or` | `kleene` (true: Kleene values), `time`, `value`, or `sig` with `t` or `other` | `FiniteSignal.mk?`, `.at?`, `.combine?` (min, max, the negation); `sig` or `value` |
| `finiteSignal.combine`, `cutoff`, `findIntervals`, `max` | `sig` with `other` and `operation`, `dur`, `match` or `atLeast`, `I` | `.combine?`, `.cutoff?`, `.findIntervals` (closed intervals), `.max` |
| `finiteSignal.indicator`, `set` | `dur`, `I`, `val`, or `sig`, `I`, `value` | `.indicator?` (Kleene: the values mapped), `.set?`; an interval read by its bounds, `inf` past the duration |
| `finiteSignal.until` | `lhs`, `I`, `rhs`, `low`, `up`, `eps` (default `2^-52`) | `nearest`: `FiniteSignal.untilCora?`, CORA.cpp's `until(I, rhs, low, up)`, Boolean or Kleene. Sound dtypes: `FiniteSignal.untilFloat?` (Boolean, `low` false and `up` true only; true only where the exact until is, `untilFloat?_inner`) |
| `finiteKleeneSignalBuilder.`: the constructor, `setPossiblyTrue`, `setPossiblyFalse`, `kleeneSignal` | `dur`; `possiblyTrue`, `possiblyFalse` (finite Boolean signals), `I` | `FiniteKleeneSignalBuilder.mk?`, `.setPossiblyTrue?`, `.setPossiblyFalse?` (an `I` from past the duration to `inf` changes nothing), `.kleeneSignal?`; the two signals, or the Kleene `sig` |
| `atomicProposition.containsLoc` | `locs`, `loc` (0-based) | `AtomicProposition.containsLoc`; `value` |
| `atomicProposition.evaluatePoint` | `set` (a box), `dims` (0-based), `locs`, `loc`, `x` | `AtomicProposition.evaluatePoint` (`evaluatePoint_sound`); `value` |
| `atomicProposition.canBeTrue`, `canBeFalse` | the same with a box `S` for `x` | `AtomicProposition.canBeTrue`, `.canBeFalse` (`canBeTrue_sound`, `canBeFalse_sound`): `false` proves that no point of `S` satisfies, or violates, the proposition; `value` |

Only `until` rounds, so every other op answers alike at every dtype. Bit for bit against CORA.cpp's
Python bindings at `nearest`: fixtures 11000-11272 of `requests-unsound.jsonl` (11000-11089 of
`requests.jsonl` at `binary64`), and 81,000 random cases:
signals on the eighths and halves up to 8, a fifth of the times not dyadic (`0.1`, `1/3`,
...), with the same draws for the intervals of `until`. The set tests of
`evaluatePoint`, `canBeTrue` and `canBeFalse` are exact and for boxes only; CORA.cpp's carry a
tolerance (`100 eps`, `within_tol` and `x + tol` rounded to nearest). Not served: `findLast`, `allTrue` and `anyTrue` of Kleene and four-valued signals, which
CORALean does not define.

RTL and the analyzers of CORA.cpp's PR #610 (`Ops/RtlOps.lean`, `Ops/AnalyzerOps.lean`,
`Ops/OnlineAnalyzerOps.lean`). An RTL formula is `{"op":"all","args":[φ]}` (φ in `StlCodec`'s
format), `and`, `or` with two arguments, or `{"op":"next","args":[ψ],"time":t}`. An atomic
proposition is `{"name","set","dims","locs"}`: a box, the 0-based coordinates it constrains
(default the first ones), the locations it holds in (CORA's numbers from 1; none: all). A
reachable set is a list of branches `{"parent","loc","sets"}` (parent 0 for a root, else the
1-based index of an earlier branch), each step `{"set","lo","hi"}` over the closed `[lo, hi]`.
Every set is a box, tested by the box instances of `Specification/Instances.lean`
(`containsBoxOuter`, `isDisjointBoxOuter`). The signals of a reply are by name, in the finite
signal format above.

| ops | fields | definition |
|---|---|---|
| `rtl.rtl`, `and`, `or`, `next` | `n`; `phi`, or `lhs`, `rhs` (either may be absent), or `psi`, `time` | `Rtl.all`, `Rtl.and?`, `Rtl.or?`, `Rtl.nextFloat?` (CORA's test that `time` is a multiple of 0.5); `psi`, `null` where CORA returns `[]` |
| `trajectoryAnalyzer.analyze` | `n`, `aps`, `t`, `x` (`K x n`), `loc` (per sample, from 1) | `TrajectoryAnalyzer.analyze` of the first trajectory; the Boolean `sigs` |
| `reachSetAnalyzer.reachSetAnalyzer`, `analyzeTimeInterval`, `signals` | `n`, `aps`, `dur`, `masks` (finite Boolean signals by name), `steps` (`{"set","loc","lo","hi"}`) | `ReachSetAnalyzer.mk?`, then `.analyzeTimeInterval` per step, `.signals`; the Kleene `sigs` |
| `reachSetAnalyzer.analyzeSingle`, `analyze` | the same, `R` (a branch, or the branches) | `.analyzeSingle`, `.analyze` (a fresh analyzer per path, the branches in CORA's order); `sigs`, or `branches` |
| `onlineReachSetAnalyzer.onlineReachSetAnalyzer`, `observeSet`, `forcePropagation`, `getVerdict` | `n`, `aps`, `phi` (desugared, over `{"op":"ap","name"}`), `propFreq`, `drop`, `eps`, `obs` (`{"set","I","loc"}`), `force` | `OnlineReachSetAnalyzer.mk?`, `.observeSetFloat` per observation, `.forcePropagationFloat` if `force`, `.getVerdict`; `verdict` (four-valued) and `numObservations`. A `True` or `False` is the exact analyzer's (`observeSetFloat_sound`, propagation after every observation of disjoint times). `eps` (default `0`) is the tolerance of a tie; other than `0` at `nearest` only |

The structure ops answer alike at every dtype: they copy the numbers or compare them. Bit for bit
against CORA.cpp at `nearest` (`test_lean_spec_analyzers`, random formulas, polytopes,
trajectories, reachable sets and online runs): fixtures 11720-11747 of `requests.jsonl` and
11720-11728 of `requests-unsound.jsonl`. CORA's `rtl/next` accepts a time within `1e-8` of a
multiple of 0.5 on one side only; CORA.cpp's tolerance is symmetric, so the test draws exact
multiples and clear non-multiples. Not served: `onlineAnalyzerNode` by itself (the online ops
run its `observeSet`, `propagate` and `setPropagated` through the analyzer).

`specification.dockingPolytope` evaluates, in this order (CORA.cpp's `aux_docking_polytope(n, sides)` of
`benchmark_neur_net_contr_reach_arch26_ainncs_b.cpp` in brackets; at `nearest` the result is bit for bit its
output, for `N = 16, 32, 64` and `n = 0.001027` checked against the compiled C++ at `-O0` and `-O3`):

1. `pi = 4 atan(1)`: `piDown`, `piUp` with `atanDown`, `atanUp` at one, quadrupled by two doublings
   (`pi = 3.14159265358979323846`; `4 atan 1` is the same double).
2. `phi_j = (2 pi j) / N` with `2 pi` the sum `pi + pi`, the product with `j`, then the quotient by `N`,
   all rounded up (`2 * pi * k / sides`); `angleDown` is the same from below. `pi / N` is `halfUp`,
   `halfDown`; `j` and `N` as `intUp`, `intDown` (exact up to `2^53`).
3. `shrink = max 0 (min 1 (1 - ratUp(1/10^9)))` (`shrink = 1.0 - 1e-9`).
4. `a_j = cosDown(phi_j)`, `b_j = sinDown(phi_j)`; at `nearest` the machine's `cos`, `sin` (`std::cos(phi)`, `std::sin(phi)`).
   Their error against the exact `cos`, `sin` of `2 pi j / N` is at most the width `cosUp - cosDown`
   plus the width `phi_j - angleDown` of the angle (`cosErr`, `sinErr`); `eps` is the largest, at least `0`.
5. `kappa0 = cosDown(halfUp) - ((halfUp - halfDown) + (eps + eps))`, rounded down; `c = kappa0 shrink` rounded down (`std::cos(pi / sides) * shrink`).
6. `w = max 0 (((c 2) n / sqrtUp 2) shrink)` with the products and the quotient rounded down
   (`c * 2 * n / std::sqrt(2.0) * shrink`).
7. `beta = (1/5) c` rounded down, `1/5` as `divDown(1, 5)` (`0.2 * c`).
8. Row `j` is `(-w, -w, a_j, b_j) <= beta`.

The polytope is certified before it is returned: `0 < N`, `0 < c` and `0 <= n` are tested by the scalar's strict and
exact comparison. If one fails, `P` is the single row `0 <= -1` (empty, so inside the safe set); this is
what `N <= 2` gives, as `c` is then not positive. At `nearest` the widths of 2 and 4 are `0`
(directed and nearest roundings coincide), so `eps = 0` and the margin is CORA.cpp's `10^-9`; the sound
dtypes carry the widths, and `check_sound.py` re-derives the theorem's hypotheses (`kappa = cos(pi/N) - sqrt 2 eps_measured`, `0 <= w <= kappa 2n/sqrt 2`,
`beta <= kappa/5`) in 60-digit decimals from the response. The library's `nearest` takes libm's `cos` as exact
(`NearestUnsound`); the real libm error (about `6e-16` for `N = 16, 32, 64`, measured with the same check) is far below the `10^-9`
margin, which is why CORA.cpp needs no change.

`polyZonotope.` (`Ops/PolyZonotopeOps.lean`; `zonotope.polyZonotope` and `interval.polyZonotope` in `Ops/ConversionOps.lean`).
A set is `{"c","G","GI","Exp","E","id"}` (`G` is `n x h`, `Exp` is `p x h`, `E` the error box, `id` the identifiers, `1..p` where
absent):

| op | fields | float definition and theorem |
|---|---|---|
| `polyZonotope.constructor` | `P` | `PolyZonotope.construct` (`construct_outer`): zero generators go, equal exponent columns are added, in the order of CORA's `removeRedundantExponents` (the columns sorted by a hash drawn from MATLAB's `RandStream('mt19937ar','Seed',0)`, singles first) |
| `polyZonotope.plus` | `P` and one of `Q`, `Z`, `I`, `v` | `PolyZonotope.plus` (`plus_outer`) with `Zonotope.ofIndep` for `Z`, `I`, `v` |
| `polyZonotope.mtimes` | `M`, `P` | `PolyZonotope.mtimes` (`mtimes_outer`) |
| `polyZonotope.zonotope` | `P` | `PolyZonotope.zonotopeFold` (`zonotopeFold_contains`): CORA's order `[G(:, ~isEvenColumn), 0.5 * Gquad, GI]` |
| `polyZonotope.interval` | `P` | `zonotopeFold` then `Zonotope.interval` |
| `polyZonotope.reduce` | `P`, `order`, `method` (`girard`) | `PolyZonotope.reduceCora` (`reduceCora_outer`): the ranking of CORA's `reduce`, then `reduceSplit` (`reduceSplit_outer`) |
| `polyZonotope.enclose` | `P`, `Q` | `PolyZonotope.encloseShared` (`encloseShared_outer`) after padding both sets to the union of the identifiers |
| `polyZonotope.dim` | `P` | the length of `c` |
| `polyZonotope.project` | `P`, `dims` (0-based) | `PolyZonotope.project` (`project_outer`): the center and both blocks of generators at `dims`, exponents and identifiers kept |
| `polyZonotope.compact` | `P` | `PolyZonotope.compactCora` (`compactCora_outer`): `foldConstants`, `compactFactors`, then `construct`, CORA.cpp's `compact`; the identifiers of the dropped factors go |
| `polyZonotope.quadMap` | `P`, `Q` (array of `n x n` matrices) | `PolyZonotope.quadMapCora` (`quadMapCora_outer`), CORA's `quadMap` as CORA.cpp computes it. The products `j <= k` of the columns of `[c G]` (`j` outer) are `M_jj` and `M_jk + M_kj` of `M = [c G]' Q [c G]`, with the exponents `E_j + E_k`. The independent part is `Zonotope.quadMapTriFiltered` of `(0, GI)` (the box with it) plus `Zonotope.quadMapMixed` of `zonotope(c, G, E)` against it and of it against that zonotope, added left to right; `quadMapMixed` (`quadMapMixed_outer`) takes the entries of `[c1 G1]' Q [c2 G2]` column-major, the first as the center, then CORA's filter. Then CORA's constructor, the constant column into the center (`foldConstants`), and the zero independent generators dropped. Without dependent generators it is `quadMapTriFiltered` of `(c, GI)` |
| `polyZonotope.replaceId` | `P`, `idNew`, `idOld` (absent: every identifier is renamed) | `PolyZonotope.replaceId`: factors with a common new identifier merge, their exponent rows added; the distinct identifiers in order of first occurrence; nothing rounds |
| `polyZonotope.restoreId` | `P`, `ids` | `PolyZonotope.padBack`: the identifiers the set lacks appended at exponent 0 |
| `polyZonotope.rmId` | `P`, `ids` | `PolyZonotope.rmId` (the factors fixed at 1), then `construct` (equal columns added in CORA's hash order, zero ones dropped) |
| `polyZonotope.onlyId` | `P`, `ids` | `PolyZonotope.onlyId`, each part through `construct`; `P1` (the factors `id`, with the center), `P2` (the rest, center 0, the independent block) |
| `polyZonotope.noIndep`, `lift` (`N`, `dims`) | `P` | `PolyZonotope.noIndep`, `PolyZonotope.reindex` |
| `polyZonotope.origin` | `n` | `P`: `PolyZonotope.origin` (`origin_exact`), no generators and no identifiers; fixtures 19326, at `nearest` 19350 |
| `polyZonotope.isBounded`, `isFullDim`, `isequal` (`Q`, `tol` 0), `representsa` (`type` `point`) | `P` | `value`: constant `true`, `PolyZonotope.isFullDim`, `PolyZonotope.isequal` (structural and in order: a `true` is a proof, CORA.cpp's compares after `compact` and up to order), `PolyZonotope.representsa_point` |
| `polyZonotope.sum` | `P`, `L` (sets with the identifiers of `P`) | `PolyZonotope.sum`, then `construct`; the center `c + (L0.c + (L1.c + ...))` |
| `polyZonotope.restructure` | `P` | `PolyZonotope.restructure`; the fresh factors get the identifiers above the set's |
| `polyZonotope.jacobian` | `P`, `factor` (an identifier) | `PolyZonotope.jacobian` along the factor `id`: every column kept, `E k i` copies added from the right |
| `polyZonotope.linComb`, `convHull` | `P`, `Q` (optional for `convHull`) | `PolyZonotope.linComb`, `PolyZonotope.convHull`, without `Q` `PolyZonotope.convHullSelf`: the segments taken `clog2` of `max(n, 2)` times on each set, of `n + 1` times on one, so that they hold the convex hull (`convHull_outer`, `convHullSelf_outer`); the identifiers `1 .. p` |
| `polyZonotope.getSubset`, `resolve` | `P`, `ids`, `val` (`getSubset`) or `x` (`resolve`, in ascending identifier order), numbers only | `PolyZonotope.getSubset` at `(value, 0)` one factor after the other, then CORA's ending: `construct`, `foldConstants`, `compactFactors`; the box form of `getSubset` is not served |
| `polyZonotope.matMap` | `P`, `Q`, `n`, `k`, `m` | `PolyZonotope.matMap` of the matrices stored column by column, both sets over the sorted union of the identifiers |
| `polyZonotope.cubMap` | `P`, `T` (`m` blocks of `n` matrices) | `PolyZonotope.cubMap` (`absorbRounding` first; the fresh factors get the identifiers above the set's) |
| `polyZonotope.partZonotope` | `P`, `ids` | `PolyZonotope.partZonotope` (the groups in the order of `List.dedup`); fresh identifiers above the set's |
| `polyZonotope.outerApprox` | `P`, `tol`, `ids` | `PolyZonotope.outerApprox` with `boxOut` |
| `zonotope.polyZonotope`, `interval.polyZonotope` | `Z`, `I` | `Zonotope.polyZonotope` (identity exponents) then the constructor |
| `polyZonotope.split` | `P`, `dim` | `PolyZonotope.splitBox` (`splitBox_outer`), CORA.cpp's `split(dim)`: the box of `zonotopeFold`, as the zonotope of its midpoint and half-widths (`Interval.zonotopeHalfWidth`, a generator per coordinate, `zonotopeHalfWidth_contains`), halved along coordinate `dim` (`Zonotope.split`), each half `Zonotope.polyZonotope` through the constructor; `P1`, `P2`, each on the identifiers `1..n` (CORA.cpp draws fresh ones). CORA splits the `methC` parallelotope instead (`PolyZonotope.split`, not served) |
| `polyZonotope.mul` | `P`, `Q` | `PolyZonotope.mul` (the entrywise product of two sets over the same factors and identifiers: the columns of both with the center, every pair, the first set's the slower index, the exponents added; no rounding error at `nearest`). The exponent algebra of CORA.cpp's `priv_multiply` (CORA.cpp#602) |

Deviations are listed in `references/coverage/contSet/polyZonotope.md`. A constant (all-zero exponent) column goes whole into the
center, where CORA halves it; this is the only mismatch of `zonotope`, `interval` and `reduce` against MATLAB on integer data.
A merged sum of three or more equal columns is added from the right.

CORA.cpp's constructor also drops a merged column whose sum is zero; `quadMap` (and
`conPolyZono.quadMap`) drops it after `construct`, which leaves it; the other ops keep `construct`.

The polynomial-zonotope conversions of CORA.cpp's PR #594 (`conPolyZono` of a polynomial zonotope is
`conPolyZono.ofPolyZonotope`) agree with CORA.cpp on its lean backend bit for bit at `nearest`: fixtures
10875-10915, and 200 to 800 random cases per op (`split`, `conPolyZono.quadMap`,
`taylm.fromPolyZonotope`, `taylm.polyZonotope`, `taylm.conPolyZono`, `conPolyZono.ofPolyZonotope`,
`conPolyZono.rescale`). A `half` of a subnormal is NaN at `nearest` (`Binary64.half`), where
CORA.cpp's `0.5 x` is the subnormal: `split` of a box of subnormal width differs there, so
`rescaleCora` and `polyZonotopeCora` multiply or divide instead. The linear combination of two
zonotopes, `center` of a box and the proven linear reach take `halfUp` and `halfDown` instead
(`Global/Float/HalfRounded.lean`): `half` where that is a number, else the product with `1/2` rounded
outward. At `nearest` that is CORA.cpp's `0.5 x` for every `x` (fixtures 14000-14015). Not served, with the reason in
`references/coverage/contSet/polyZonotope.md` and `conPolyZono.md`: `containsPointSet` (the
containment test `contains(..., 'exact')` of every reduced zonotope), `addedTermsHessian` (CORA.cpp's
symbolic `Expr` derivatives, evaluated in their own order), `polytope` and `ellipsoid` of both classes
(convex hulls, `eig` of the frame), and `conPolyZono.conZonotope` (CORA.cpp's `extend` and
`linearize` forms, not yet in CORALean's order).

`enclose` of sets with equal numbers of independent generators lays them out as CORA does (the center column in the middle); with unequal numbers it uses `Zonotope.linComb`'s layout, not CORA's `Gadd`.
With other identifiers and a constant dependent generator it is refused. `check_sound.py` samples points of the input sets and
requires them in the output (`check_polyzono_op`).

`nnLayer.` and `neuralNetwork.` (`Ops/NnOps.lean`):

| op | fields | float definition |
|---|---|---|
| `nnLayer.evaluateZonotope` | `layer`, `Z` (zonotope), `poly_method` | `Layer.linear`, `Layer.relu`, `Layer.leakyRelu`, `Layer.sigmoidSingh`, `Layer.tanhSingh` (or `Layer.sigmoidRegression`, `Layer.tanhRegression`, or `Layer.sigmoid`, `Layer.tanh`) at the zonotope; `Z` |
| `nnLayer.evaluatePolyZonotope` | `layer`, `P` (polynomial zonotope), `poly_method`, `errorForm` | the same layers at the polynomial zonotope; `P`, and `l`, `u`, the ranges of the input set as the layer reads them (`PolyZonotope.range`, below) |
| `neuralNetwork.evaluate` | `layers`, `Z` or `P`, `poly_method`, `errorForm` | the layers in order, each as above |
| `nnLayer.relaxation` | `kind`, `l`, `u`, `alpha`, `k`, `p`, `tiny`, `method` | `signRelaxation`, `floorRelaxation`, `squareChordTangentRelaxation`, `expChordRelaxation`, `reciprocalRelaxation`, `cubeRelaxation`, `inverseRelaxation`, `softplusLineRelaxation`, `rootLineRelaxation`, `invSqrtRootLineRelaxation`, `sigmoidSecantRelaxation`, `tanhSecantRelaxation`, `trigRelaxation` or `reluRelaxation` per neuron (below); `slope`, `offset`, `error` |
| `nnLayer.productLine` | `Z` (dimension `2 n`), `dr`, `p`, `tiny` | `productLine` (`productLine_encloses`; CORA.cpp's `priv_product_line`) per pair `a_i`, `b_i` (rows `i` and `n + i`); `slope` (`2 n`: `c_b`, then `c_a`), `offset`, `error` (`n`) |
| `nnLayer.productPlanes` | `Z`, `dr`, `p`, `tiny` (as `productLine`), `l`, `u` (`2 n`), `mix`, `side` (`n`), `up` | `productSetPlane` (`productSetPlane_holds`; CORA.cpp's `priv_product_planes` for one row) per pair; `slopeA`, `slopeB`, `offset` (`n`) |
| `nnLayer.productBackward` | `Z`, `dr`, `p`, `tiny` (as `productLine`), `l`, `u` (`2 n`), `Lambda` (rows on the outputs), `c`, and `mix`, `side` (a row per row of `Lambda`), both optional | `productLineBackward` (`productLineBackward_le`), the step of CORA.cpp's `priv_backward_lower`. The constant plus `max(Lambda, 0) . (offset - error)`, then plus `min(Lambda, 0) . (offset + error)`. The rows are `[c_b Lambda_a; c_a Lambda_a]`, their rounding is charged at the largest operand. With `mix` each row takes the planes of `nnLayer.productPlanes` at its own `mix` and `side` (`productSetPlaneBackward`, `productSetPlaneBackward_le`), CORA.cpp's step of `aux_optimized`. Reply `Lambda`, `c`; fixtures 15896, 15898 |
| `nnLayer.derivative` | `activation` (a name of `neuralNetwork.evaluatePoint`), `l`, `u`, `k` (default 12) | `ActivationName.derivRange` (`derivRange_mem`, `ActivationName.fn_hasDerivAt`), CORA.cpp's `priv_derivative`, one point at nearest and `0` at a kink. For `product` it is the other operand (`productDerivative_hasDerivAt`). Reply `slope`; fixtures 15893 to 15895 |
| `nnLayer.lineJacobian` | `kind` (`square`, `sigmoid`, `tanh`), `l`, `u`, and for the last two `method` (`singh`, `bounds`), `k` | the derivatives of the line on `[l_i, u_i]` in its bounds, CORA.cpp's `priv_other_jacobian`: `squareLineJacobianFloat`, `singhLineJacobianFloat` or `secantLineJacobianFloat` (`_outer` each; `squareChordTangentRelaxation_lineJacobian`, `singhLineJacobian_isDerivativeOf`, `secantLineJacobian_isDerivativeOf`), for `tanh` on the doubled range and then `LineJacobian.doubledFloat`. `sigmoid` and `tanh` need `l < u`. Reply `slope_l`, `slope_u`, `offset_l`, `offset_u`, `error_l`, `error_u`, a column of intervals each, points at nearest; fixtures 19105 to 19121 |
| `nnLayer.softmaxUpperLine` | `W`, `b`, `l`, `u` (the sums'), `ld`, `ud` (the arguments'), `k`, `p` | `softmaxUpperLine` (`softmaxUpperLine_holds`; CORA.cpp's `priv_softmax_line`) per row; `exists`, `offset`, `scale`, `e` |
| `nnLayer.softmaxSumBounds` | `W`, `b`, `l`, `u`, `k` | `softmaxSumBounds` (`softmaxSumBounds_encloses`; CORA.cpp's `aux_box_image` of a softmax's sums); `inf`, `sup` |
| `nnLayer.polyError` | `activation` (`relu`, `sigmoid`, `tanh`), `coeffs` (a row per neuron, the constant first), `l`, `u`, `cells` (1024), `k` (26) | `polyErrorFit` (`polyErrorFit_encloses`; CORA's `computeApproxError` for any fit): the recentred `coeffs` and `d` with `\|f - p\| <= d` on `[l, u]`, over `cells` cells per piece by `(b - a)^2 / 8 max \|g''\|`, the ReLU split at `0`; fixtures 19000 to 19005 |
| `neuralNetwork.backwardBound` | `layers` (`linear`; `relu` with `l`, `u`, `alpha`), `x`, `r`, `C`, `steps`, `step`, `beta1_pow`, `beta2_pow`, `adam_floor` | `Float.CrownNet.backwardBound` (`Float.CrownNet.backwardBound_le`, `crownReluLines_holds`; CROWN, below); `lower`, one per row of `C`. With `steps`, `Float.CrownNet.alphaBound` (`CrownNet.alphaBound_le`; CORA.cpp's `priv_backward_alpha`) and `steps`, fixtures 15926, 15927 |
| `neuralNetwork.crownBounds` | `layers` (`linear`; `relu` with `l`, `u`, `carry`), `x`, `r`, `windows`, `steps`, `step`, `beta1_pow`, `beta2_pow`, `adam_floor` | `Float.CrownNet.tighten` (`CrownNet.tighten_layerBounds_hold`; CORA.cpp's `priv_crown_bounds`, below); `layers`, per ReLU layer `l` and `u`, fixtures 15928, 15929 |
| `neuralNetwork.backwardBound`, `crownBounds` of other layers | `layers` as above and `exp` (`k`, `p`, `tiny`), `reciprocal` (`p`), `cube` (`p`), `product` (the operands' set `Z`, `dr`, `p`, `tiny`), `softmax` (`k`, `p`, `tiny`, `W`, `b`, `sum_l`, `sum_u`, `sum_carry`), each with `l`, `u`, `carry`; `product_start` | `Float.CrownChain.bestBound` (`CrownChain.bestBound_le`) and `Float.CrownChain.tighten` (`CrownChain.tighten_traces`), CORA.cpp's `priv_backward_lower` and `priv_crown_bounds` (below); fixtures 15934 to 15937 |
| `neuralNetwork.slopeGradient` | `layers` (as `verifyZonotack`), `x`, `r`, `slopes` (a column per ReLU layer), `gc` (column), `gG` (a row per output, a column per generator), `box` (`false`) | `Float.ReluLayer.encloseChain` at the slopes (`ReluLayer.encloseChain_enclosesSharing`, at any slopes) and `Float.ReluLayer.slopeGradient`, CORA.cpp's `priv_alpha_gradients`; `Z`, with a generator per input and per ReLU neuron, and `gradient`, the derivatives in the slopes of a function of `Z` with the derivatives `gc`, `gG`, every step rounded up (no theorem). With `box` boxes of the real one (`ReluChain.slopeGradientFloat_outer`), the derivative where no line has a kink (`ReluChain.slopeGradient_hasDerivAt`); at `nearest` both ends are the number without `box`. Fixtures 15932, 15933, 19100-19104 |
| `neuralNetwork.evaluateGraph` | `layers` (`W`, `b`, `source`, `residuals`, `activation`, `slots`, `p`, `tiny`, `k`), `Z` | `Float.GraphNet.evaluateGraph` (`GraphNet.evaluateGraph_encloses`; CORA.cpp's `ZonoNet::forward`, below); `Z`, the last output |
| `neuralNetwork.rootCheck` | `layers` (as `evaluateGraph`), `lo`, `hi`, `A`, `b`, `K`, `verified_margin` | `Float.GraphNet.rootSafe` (`GraphNet.rootSafe_sound`; CORA.cpp's `lean_root_check`); `verified` |
| `neuralNetwork.evaluatePoint` | `layers` (`W`, `b`, `source`, `residuals`, `activation`), `x`, `k` | `Float.NamedNet.evaluateBox` at the point (`NamedNet.evaluateBox_encloses`; CORA.cpp's `priv_evaluate_points`, below); `Y` (`{inf, sup}`), fixture 15886 |
| `neuralNetwork.isCounterexample` | as `evaluatePoint`, and `lo`, `hi` (a row per case), `A`, `b`, `K`, `cases` | `Float.NamedNet.violatesAt` (`NamedNet.violatesAt_sound`; CORA.cpp's confirm check of `sat`); `value`, fixture 15887 |
| `neuralNetwork.combineVerdicts` | as `isCounterexample` without `x`, and `steps` (each `status`: `sat` with `x`, `unsat`, `unknown`; or `chunks`, each with `cases` and its answer) | `Float.NamedNet.combineVerdicts` (`NamedNet.combineVerdicts_sound`, `SetBasedNet.chunksVerdict_verified`; CORA.cpp's `NeuralNetwork::verify`, below); `status`, for `sat` the point `x`, fixtures 15956 to 15958, 15984 to 15987 |
| `neuralNetwork.windowBounds` | `layers` (`conv`; all but the last with `l`, `u`), `x`, `r`, `windows` (`pixel`, `channels`), `steps`, `step`, `beta1_pow`, `beta2_pow`, `adam_floor` | `Float.CrownNet.windowBounds` (`CrownNet.windowBounds_holds`; CORA.cpp's `priv_window_bounds`, below); `pixels`, `lower`, `upper`, fixtures 15888, 16180 (the order of the sums) |
| `neuralNetwork.verifyCases` | `lo`, `hi` (a row per case), `K`, `cases`, `max_rows` | `SetBasedNet.outerBox`, `SetBasedNet.caseChunks` (`holdsOnBoxes_of_outerBox`, `holdsOnBoxes_of_caseChunks`), CORA.cpp's `aux_boxes` and `aux_chunk_cases`. Each end joined with its nearest binary32 number, and the cases in chunks of at most `max_rows` rows, `K` per polytope of `cases`. Reply `lo`, `hi`, `chunks`, and `search_lo`, `search_hi`, the binary32 numbers of the boxes, in which counterexamples are searched (`SetBasedNet.innerBox`); fixture 15889 |
| `neuralNetwork.sameForms` | `layers`, each `W`, `b`, without activations | `CrownNet.sameForm` (`CrownNet.sameForm_traces`): per neuron the first one that is the same, where the layers above pick entries of a layer whose rows agree for both. `same`; fixture 15899 |
| `neuralNetwork.evaluateTaylm` | `layers` (`linear`; `relu`, `sigmoid`, `tanh` with `k`; `order`), `x` (Taylor models), `poly_method`, `regression_error` | `SoundLayer.affineTaylm`, `SoundLayer.activationTaylmFit` in turn (`Layer.affineTaylm_encloses`, `Layer.activationTaylmFit_encloses`, `reluSinghQuadRelaxation_encloses`; CORA.cpp's `NeuralNetwork::evaluate_taylm`, below); `Y`, the output models |
| `nnLayer.mergeBuckets` | `kind` (`relu`, `sigmoid`, `tanh`) | `ActivationKind.mergeValues` (`ActivationKind.mergeValues_iff`; CORA's `getMergeBuckets`); `buckets`, the finite limits of the activation |
| `nnLayer.groupSort` | `groupSize`, `x` | `groupSortFloat` (`groupSortFloat_perm`, `groupSortFloat_sorted`; CORA's `nnGroupSortLayer`); `y`, each group of `groupSize` consecutive entries sorted ascending (stable), the last one possibly shorter |
| `nnLayer.generatorReduction` | `maxGens`, `Z` | `Zonotope.reduceShortest` at `maxGens - n` (`Zonotope.reduceShortest_outer`; CORA's `nnGeneratorReductionLayer`); `Z` |
| `neuralNetwork.normalForm` | `n` (inputs), `layers` (`linear`, `elementwiseAffine` with `scale` and `offset`, `identity`, or an activation of any other `kind`) | `Float.WeightNetwork.normalForm` (`WeightNetwork.normalForm_encloses`; CORA's `getNormalForm`); `layers`, the fused `linear` layers (`W`, `b` as boxes `inf`, `sup`) and the activations in order |
| `neuralNetwork.propagateBounds` | `layers` (`W`, `b`, `activation` `relu` or `identity`), `bounds` (`{l, u}` or `null`, one per layer), `i` | `Float.IntervalChain.fwd` from layer `i`'s ReLU to the next ReLU layer, met with its stored bounds (`IntervalChain.fwd_outer`; CORA's `propagateBounds`); `bounds` |
| `neuralNetwork.backpropIntervalBatch` | `layers` (as above), `l`, `u`, `gl`, `gu` | `Float.IntervalChain.backprop` (`IntervalChain.backprop_outer`; CORA's `backpropIntervalBatch`); `gl`, `gu` as boxes |
| `neuralNetwork.backprop` | `layers` (as above), `x`, `g` | the same at the point `x` and the gradient `g` (CORA's `backprop`); `g` as a box |
| `neuralNetwork.sensitivity` | `layers` (as above), `x`, `floor` | `Float.IntervalChain.sensitivityStack` (`IntervalChain.sensitivityStack_outer`, no smoothness; CORA's `calcSensitivity`); `J` as a box. With `floor` also `input`, `layer_sum`, `layer_max` of CORA.cpp's `ZonoNet::sensitivity` (`max_i max(\|S_ij\|, floor)`, `sum_i \|S_ij\|`, per ReLU layer), each in a box of the real one (`IntervalChain.sensitivityMagnitudes_outer`), fixtures 16224, 16225 |
| `neuralNetwork.backpropZonotopeBatch` | `layers` (as above), `Z` (`c`, `G`; no `E`), `gc`, `gG` (`k x q`, one column per generator of the output), `exact` (absent or `false`) | `Float.HeldChain.backprop` of `W` and the forward pass's slopes (`HeldChain.backprop_outer`; CORA's `backpropZonotopeBatch` without `exact_backprop`); `gc` as a box, `gG` (`n x h`, the input's generators) as a box, `slopes` (per layer, `null` without a ReLU) |
| `nnLayer.backpropZonotopeBatch` | `layer` (`{"kind":"linear","W","b"}` or `{"kind":"relu"}`), `Z` (the ReLU's input set), `gc`, `gG`, `exact` | the same for one layer: `W' gc`, `W' gG`; or `m .* gc`, `m .* gG` at the input's `h` generators, `m` the slopes at the bounds of `Z`; `gc`, `gG` as boxes, `slopes` for a ReLU |
| `neuralNetwork.computeFGSMAttack` | `layers` (as above), `x`, `t`, `epsilon`, `k` (the exponential's depth, default 10; ignored at `nearest`) | `Float.IntervalChain.fgsmAttack` with `softmaxLossDer` (`IntervalChain.fgsmAttack_outer`, `softmaxLossDer_encloses`; CORA's `computeFGSMAttack` with its default loss); `z` as a box |
| `neuralNetwork.getInputNeuronOrder` | `layers` (as above), `method` (`in-order`, `snake`, `sensitivity`), `x` (for `sensitivity`), `inputSize` (`[C, H, W]`) | the pixels in order, `snakeOrder` of CORA.cpp's row-major `H x W` image, or `Float.IntervalChain.getInputNeuronOrder` at `sensitivity` (`IntervalChain.getInputNeuronOrder_eq`; CORA's `getInputNeuronOrder`); `order` (0-based, `null` where a sound box cannot rank two pixels) |
| `neuralNetwork.getNumNeurons`, `getNumParams`, `getRefinableLayers` | `layers` (as above) | the input width of every layer and the output width of the last (`numNeurons`); the entries of every `W` and `b` (`numParams`); the 0-based layers whose activation is not the identity (`layers`) |
| `neuralNetwork.getOrderPattern` | `layers`, `orders` (per layer, a list of naturals; optional) | the order of every neuron of the refinable layers, CORA.cpp's `aux_expand`; `pattern` |
| `neuralNetwork.prepareForZonoBatchEval` | `layers`, `numInitGens`, `numApproxErr` (naturals or `"inf"`, the default) | CORA's count: `numGen` after the last layer and, per layer, `[first, count]` of its approximation errors' generators (0-based; `null` without an activation); `approxErrGens` |
| `neuralNetwork.castWeights` | `layers` (as above), at the dtype of the cast (`ieee:binary32`, CORA's `single`) | every `W` and `b` rounded to nearest, ties to even (`roundToScalar`); `layers` |
| `neuralNetwork.resetApproxOrder` | `layers` | the order 1 of every neuron of the refinable layers; `pattern` |
| `neuralNetwork.refine` | `layers`, `orders` (as `getOrderPattern`), `heuristic` (per layer a list of scalars, or `null`), `type` (`all`, `layer`, `neuron`), `heuristicKind` (`approx_error`, `layer_bias`, `all`), `maxOrder` (5), `gamma` (0.1) | CORA.cpp's `refine`: the orders of every neuron after one step; `orders`. At `nearest` only |
| `neuralNetwork.generateRandom` | `inputs`, `outputs`, `layers`, `hidden` (0 or absent: drawn), `sizeDraws` (the units of the sizes drawn, in that order), `draws` (per layer `{W, b}` of units in `(0, 1]`) | CORA.cpp's `randi` `min(hi, lo + floor(u (hi - lo + 1)))` for each size drawn and `2 u - 1` for every weight; the sizes and `network` (`W`, `b` as boxes) |
| `neuralNetwork.initWeights` | `layers`, `method` (`glorot`, `shi`), `which` (0-based, default all), `draws` (per layer drawn again a column of units: `m n` for glorot, `m n` rounded up to even for shi) or, for shi, `normals` (per layer the `m n` standard normals) | glorot `u (2 a) - a`, `a = 1 / sqrt(n)`; shi Box-Muller as CORA.cpp's `Rng::normal`, `sqrt(c) / n sqrt(-2 log u1) cos(c u2)` (and `sin` for the second of a pair), `c` the double nearest `2 pi`, and with `normals` `z sqrt(c) / n` of each (CORA's `normrnd`, `randn .* sigma`); `layers` (`W` as boxes, `b` zero) |
| `nnLayer.findRegionPolys` | `activation` (`relu`), `tol`, `order` (at least 1), `lMax`, `uMax`, `cells` (1024) | CORA.cpp's `find_region_polys` between the two outer regions: per region the regression fit (`10 (k + 1)` points, the Vandermonde matrix by repeated products, Householder least squares) and the ReLU's error. The error is that of `nnLayer.polyError` over `cells` cells (`polyErrorFit_encloses`), not yet CORA.cpp's two-piece maximum. Then lower orders down to `0` while below `tol`; `regions` (`l`, `u`, `p` highest power first, `d`), sorted by `l`. At `nearest` only |
| `neuralNetwork.nonlinearSysDT` | `layers` (as above), `x`, `u` (one offset per neuron of every layer, stacked) | CORA.cpp's `NetworkSystemDT`: `y` of `(W h + b) + u_k`, `C` (`IntervalChain.sensitivity` at `x`) and per layer the block `D_k` (the sensitivity of the rest at layer `k`'s pre-activation, every later offset an identity layer); boxes |
| `neuralNetwork.explain` | `layers` (the kinds of `evaluate`), `x`, `label`, `epsilon`, `featOrder` (0-based), `inputSize` (`[C, H, W]`), `outputThreshold` (0) | CORA's method `standard`: the logit differences as a last layer, `normalForm`, each trial a zonotope through `evaluate` at `regression` (extremum), the box test; `freed`. At `nearest` only |
| `neuralNetwork.computeReducedNetwork` | `layers` (ReLU, the last may be `identity`), `Z`, `bucketTol` (one or one per layer, 0.01), `reductionRate` (optional), `minSearches` (10) | CORA.cpp's static buckets: the reduced `layers`, `d` (`{c, r}` or `null` per layer), `merged` (0/1 per neuron, `null` for the last), `reductionRate`, `Z` the output set. At `nearest` only |
| `neuralNetwork.evaluateConZonotope` | `layers` (ReLU or identity), `c`, `G` (a zonotope, no constraints), `boundApprox` (absent or `true`) | CORA.cpp's star set and its conversion back, loop by loop; `empty`, or `c`, `G` (`n x m`), `A`, `b`. At `nearest` only |

At a polynomial zonotope a layer reads each row's range as CORA.cpp's `aux_bounds` of `evaluatePolyZonotope`
(`PolyZonotope.range`, `PolyZonotope.range_contains`): a generator with only even exponents moves the center by half of
itself and reaches half its length. The layer `{"kind": "poly", "coeffs", "d"}` of `nnLayer.evaluatePolyZonotope`
takes the fits of order `k` and their errors from the request. Proven is that the output holds `p_i(x) + e` with
`|e| <= d_i` for every point `x` of the set, hence the activation's value where `|f(x) - p_i(x)| <= d_i` on the range
(`Layer.activationPowers_encloses`). That CORA.cpp's fits and errors satisfy this is assumed, not checked; its `l`, `u`
are the ranges on which they are made.

A layer is `{"kind":"linear","W","b"}`, `{"kind":"conv","kernel","kshape","input","stride","dilation","pads","groups","b"}`, `{"kind":"convTranspose"}` (the fields of `conv`, `output` for `input`), `{"kind":"relu"}`, `{"kind":"leakyRelu","alpha"}`, `{"kind":"sign"}`, `{"kind":"square"}`, `{"kind":"sigmoid","k"}`
or `{"kind":"tanh","k"}` (`k`, the depth of the exponential's reduction, is ignored at `nearest`).

CORA.cpp's activations with
a line of their own are layers too, each the relaxation of `nnLayer.relaxation` at every neuron's box (`Layer.activation_outer_where`):
`{"kind":"exp","k","p","tiny"}`, `{"kind":"reciprocal","p"}`, `{"kind":"cube","p"}`, `{"kind":"inverse","p"}`,
`{"kind":"softplus","k","p"}`, `{"kind":"root","p"}` and `{"kind":"invSqrt","k","p"}`. A box outside the line's domain is an
error. The monotone lines take the least-squares slope at `poly_method` `regression`, Singh's at `singh`. A softmax as CORA.cpp's
`evaluate` lowers it is `linear` (the differences `x_j - x_i`), `exp`, `linear` (the sums) and `reciprocal`.

`poly_method`
is `singh` (the default), `regression` (CORA's default `'regression'`) or `curvature`; anything else is refused.
`regression_error`, for `regression` only (anything else refuses it), is `bracket` (the default) or `extremum`; the layers are then
`Layer.sigmoidRegression`, `Layer.tanhRegression` or `Layer.sigmoidRegressionExact`, `Layer.tanhRegressionExact`.
`errorForm` (a polynomial zonotope only) is `box` (the default) or `GI`. The proofs
are `Layer.sigmoidSingh_encloses`, `Layer.tanhSingh_encloses` (`Relaxation.ofSlopeMonotone_encloses`: the
slope is below the derivative on the box, so `sigma(t) - lambda t` does not fall),
`Layer.sigmoidRegression_encloses`, `Layer.tanhRegression_encloses` (the slope is clamped into the derivative bracket, whatever the regression gave),
`Layer.sigmoidRegressionExact_encloses`, `Layer.tanhRegressionExact_encloses` (any slope: the extremum is at an end or a stationary point, which is enclosed),
`Layer.activationGI_encloses`, `Layer.relu_encloses`, `Layer.sigmoid_encloses`, `Layer.tanh_encloses`. `check_sound.py` re-evaluates the network at points of the input set in
60-digit decimals and requires them in the hull of the output.

`nnLayer.relaxation` (fields `kind`, `l`, `u`, `alpha`; reply `slope`, `offset`, `error`, a column each) is one relaxation
per neuron at the box `[l_i, u_i]`, the lines of CORA.cpp's `NeuralNetwork::verify`. `kind` is `sign` (`signRelaxation`,
`signRelaxation_encloses`), `square` (`squareChordTangentRelaxation`, `squareChordTangentRelaxation_encloses`) or `relu`
(`reluRelaxation`, `reluRelaxation_encloses`): at `reluSlope`, or with `alpha` the slope `alpha_i` where the neuron crosses
zero (`u > 0`, `l < 0`; CORA.cpp's optimized slopes) and CORALean's elsewhere. The layer kinds `sign` and `square` of
`nnLayer.evaluateZonotope` and `neuralNetwork.evaluate` apply the same relaxations as activation layers.

* **Sign**: `sd(a)`, `su(a)` the sign from below and above (`ltStrict`, `le` against 0; at `nearest` both the machine's sign);
  slope 0, offset `half(sd(l) + su(u))`, error `max(su(u) - offset, offset - sd(l))`. Every value is a half, so all are exact.
* **Floor** (`floorRelaxation`, `floorRelaxation_encloses`): the same with the floors `f(l)`, `f(u)` instead of the signs,
  decided in exact arithmetic (a format without the integer below `a` takes `[a - 1, a]`). It is a layer kind of
  `nnLayer.evaluateZonotope` too.
* **Sigmoid, tanh** at `method` `bounds` (`sigmoidSecantRelaxation`, `tanhSecantRelaxation`, field `k`, CORA's `poly_method`
  `bounds`): the slope is the secant `(s(u) - s(l)) / (u - l)` clamped into the derivative's bracket (`l < u`; else the
  bracket's lower end `s(l) s(-u)`), `s` the sigmoid from above and below as in `neuralNetwork.evaluate`. The offset and the
  error are those of `regression_error` `extremum` at this slope, the error plus `(1 + |m| max(|l|, |u|)) 2^-48` (up). Tanh is
  the sigmoid's line at `[2 l, 2 u]`: slope times 4, offset times 2 minus 1, error times 2.
* **Square** (the chord-tangent band): slope `s = l + u` and `m = half(s)`. `P_up = l u + m m` is rounded up, `P_down` the same
  rounded down, and the offset is `half(-P_up)`. The error adds, left to right: `((u - l)(u - l)) / 8`, `max(l l, u u) * 2^-49`
  (CORA.cpp's margin `8 eps`), `(s_up - s_down)(2 max(|l|, |u|) + (s_up - s_down))` and `half(-P_down) - offset`. The last two
  are zero at `nearest`, where this is CORA.cpp's `priv_square_line`.
* **ReLU with `alpha`**: the ReLU's line below at the slope `alpha_i` (clamped into `[0, 1]`): `gap = max(u - alpha u, -(alpha l))`,
  `offset = error = gap / 2`.
* **The bands** (`exp`, `reciprocal`; `Relaxation.ofBand`): a slope `m`, ends `lo <= f(x) - m x <= hi` on the box and a margin `b`.
  The offset is `half(lo + hi)` (rounded down), the error `(half(hi - lo) + half((hi + lo)_up - (hi + lo)_down)) + b`, rounded
  up; the middle term is zero at `nearest`.
* **Exp** (`expChordRelaxation`; fields `k`, `p`, and `tiny`, CORA.cpp's `kTiny`, `1e-300` by default): `el = exp(l)` (down),
  `eu = exp(u)` (up), `w = u - l`; `m = max(w > 0 ? (eu - el) / max(w, tiny) : el, 0)`. `hi = max(exp(l) - m l, exp(u) - m u)`
  (up). `lo = m - m log(m)` if `m > 0` (the closed-form minimum, down), else `exp(l) - m l` if `m <= 0`, else `-(m u)` (a sound
  format that decides neither). The margin is `(eu + m max(|l|, |u|)) * 2^-48` (CORA.cpp's `16 eps`). Sound on boxes with
  `u <= 2^k / 2` (`expChordRelaxation_enclosesWhere`).
* **Reciprocal** `1 / max(x, 1)` (`reciprocalRelaxation`; field `p`): `m = -((1 / max(l, 1)) (1 / max(u, 1)))` (quotients up),
  `g(x) = 1 / max(x, 1) - m x`; `hi = max(max(g(l), g(u)), g(min(max(1, l), u)))` (up), `lo = min(g(l), s + s)` (down) with
  `s = sqrt(-m)` (CORA's root from below, `sqrtDownCora`). The margin is `(1 + |m| max(|l|, |u|)) * 2^-48`
  (`reciprocalRelaxation_encloses`).
* **Cube** `x^3` (`cubeRelaxation`; field `p`; CORA.cpp's `priv_cube_line`): `m = (l l + l u) + u u`, `g(x) = x x x - m x`.
  The stationary point `s = sqrt(m (1/3))` is taken from below (`sqrtDownCora` of `m * (1/3)` down) and from above (`sqrtUp`
  of `m * (1/3)` up), and `g` at `s` and at `-s` clamped into `[l, u]` is bounded over the clamped pair; at `nearest` each
  pair is one point. `hi = max(max(g(l), g(u)), max(g(s'), g(-s')))` (up), `lo` the same with `min` (down); the margin is
  `max(|l|, |u|)^3 * 2^-46` (CORA.cpp's `64 eps`; `cubeRelaxation_encloses`).
* **Inverse** `1 / x` for `0 < l` (`inverseRelaxation`, field `p`, CORA.cpp's `priv_inverse_line`). An `l` not above zero is
  an error. `m = -((1 / l)(1 / u))` (quotients up) and `hi = max(g(l), g(u))` (up). `lo = s + s` with `s = sqrt(-m)` (down),
  the closed-form minimum `2 sqrt(-m)` of `1 / x - m x`, which CORA.cpp's line takes too. The margin is `(1 / l) * 2^-47`
  (CORA.cpp's `32 eps`); `inverseRelaxation_encloses` holds on boxes with `0 < l`.
* **The monotone lines** (`softplus`, `root`, `invSqrt`, CORA.cpp's `priv_monotone_line`): `softplusLineRelaxation`,
  `rootLineRelaxation`, `invSqrtRootLineRelaxation`, with the fields `method`, `p`, and `k` for `softplus` and `invSqrt`.
  `f` is `log(1 + exp(x))`, `sqrt(x)` (every `l` at least `0`, else an error) or `sqrt(1 / x)` (every `l` above `0`, else
  an error). `method` is `regression` (the default, `regressionSlope` of `f`) or `singh`, the slope `1 / (exp(-l) + 1)`,
  `(1 / sqrt(u)) * 0.5` (`0` unless `u > 0`) or `-(1 / sqrt((u u) u)) * 0.5`.
* **Their bands**: with `g(x) = f(x) - m x`, `lo = min(g(l), g(u))` and `hi = max(g(l), g(u))`, then the closed-form extremum
  over the line where it exists. Softplus takes `lo = min(lo, -(m log m) - t log t)` for `0 < m < 1`, `t = 1 - m`. Root takes
  `hi = max(hi, (1 / m) * 0.5 * 0.5)` for `m > 0`. InvSqrt takes `lo = min(lo, c + c * 0.5)` for `m < 0`, with
  `c = exp(log(-m + -m) / 3)`. The offset is `(hi + lo) * 0.5`, the error `(hi - lo) * 0.5` (`Relaxation.ofBand`, no margin).
* **Their soundness**, at every slope: on the boxes of the domain (`rootLineRelaxation_enclosesWhere`,
  `invSqrtRootLineRelaxation_enclosesWhere`), and for softplus on the boxes with `u <= 2^k / 2`
  (`softplusLineRelaxation_enclosesWhere`). A sound format that decides neither branch takes `min(-m l, -m u)` for a lower
  end, `sqrt(u) + max(-m l, -m u)` for the root's upper end.
* **Sin, cos** (`trigRelaxation`, field `k` the halvings of `sin` and `cos`, CORA.cpp's `priv_trig_line` and `priv_trig_box`).
  The box `[lo, hi]` holds the end values `-+ 2^-48`, and `1` (`-1`) where a maximum `a + 2 pi k` (a minimum `a + pi + 2 pi k`)
  may lie in `[l, u]`, with `a = pi / 2` for `sin` and `0` for `cos`. That is decided as
  `ceil(t_l - (|t_l| + 1) 2^-48) <= floor(t_u + (|t_u| + 1) 2^-48)` for `t = (x - a) (1 / (2 pi))`, with binary64's `pi`
  from below and from above (one value at `nearest`). Otherwise the ends are clamped to `[-1, 1]`, and the band of slope 0
  has the margin `(|hi| + |lo|) 2^-52`. The tangent is taken where its radius is below the band's error
  (`trigRelaxation_encloses`).
* **The tangent of sin, cos** at `c = l / 2 + u / 2` has `d = max(u - c, c - l)(1 + 2^-50)`, slope `m = f'(c)` and offset
  `f(c) - m c`. Its radius is `d d / 2 + (1 + |m| max(|l|, |u|) + d) 2^-48`, plus the roundings' cost of `f(c)`, `f'(c)`
  (times `d`) and the offset, zero at `nearest`.

`nnLayer.productLine` (fields `Z`, `dr`, `p`, `tiny`) is the line of `a_i b_i` on a zonotope with an interval center of radii `dr`:
`a b = c_b a + c_a b + (x y - c_a c_b)`. In order, with `Ga`, `Gb` the generator rows and `ra`, `rb` the radii: `A = sum |Ga| + ra`,
`B = sum |Gb| + rb` (up), `lam = max(A > 0 and B > 0 ? sqrt(B / A) : 1, tiny)`. For `k` in `1`, `lam`: `S(k) = sum_j max(|(Ga_j k +
Gb_j / k)_up|, |(...)_down|) + (ra k + rb (1 / k))`, `D(k)` the same with `-` (up). `lo = max(-(D(1)^2 / 4), -(D(lam)^2 / 4))`,
`hi = min(S(1)^2 / 4, S(lam)^2 / 4)`. The offset is `half(lo + hi) - c_a c_b` (down), the error `(half(hi - lo) + (offset_up -
offset)) + (max(hi, -lo) (2 (q + 2) + 16) 2^-52 + |c_a c_b| 2^-48)` (up): CORA.cpp's margin, and the offset's rounding, zero at
`nearest`. The box `E` of `Z` is not read.

`nnLayer.productPlanes` gives per pair the plane above (`up`) or below `a_i b_i` that mixes the line of `nnLayer.productLine`,
`Z = c_b a + c_a b + z_o` with `z_o = offset -+ error`, and McCormick's planes at the operands' bounds `l`, `u`:
`P_1 = b_1 a + l_a b - l_a b_1`, `P_2 = b_2 a + u_a b - u_a b_2` with `(b_1, b_2) = (l_b, u_b)` below and `(u_b, l_b)` above.
`g`, `t` are `mix`, `side` clamped into `[0, 1]`, and each coefficient is `z + g ((p_2 + t (p_1 - p_2)) - z)`. The offset moves
outward by `(g ((|l_a| + |u_a|) (|l_b| + |u_b| + |z_a|) + (|l_b| + |u_b|) |z_b| + |z_o|)) 2^-48` and by the gap of the slopes'
two roundings times the operands, zero at `nearest`. It holds for every `mix` and `side`.

`nnLayer.softmaxUpperLine` bounds `1 / s_i`, `s = W exp(d) + b` in `[l, u]`, `d` in `[ld, ud]`, by
`offset_i - scale_i sum_t W_it e_t d_t`. Negative weights or biases are an error, and so is a `ud` above `2^k / 2`. In order:

1. `u = max(u, l)`, `y_1 = -log(u)`, `y_2 = -log(l)`, `w = y_2 - y_1`. The chord's slope is
   `c = max(w > max(1 / l, 1) 2^-48 ? (1 / l - 1 / u) / w : 1 / l, 0)`, its offset
   `a = max(1 / u - c y_1, 1 / l - c y_2) + (1 / l + c (|y_1| + |y_2|)) 2^-48`.
2. `d0 = half(ld + ud)`, `e = exp(d0)`, `S = W e + b`, `y = log(S)`, `q = (W (e d0)) / S`, `h = (W (e half(ud - ld))) / S`,
   `scale = max(c / S, 0)`.
3. `offset = (a - c (y - q)) + (c (|y| + |q| + h + 1)) (4 (n + 4) 2^-52)`, plus the slopes' rounding at the largest `|d_t|`,
   zero at `nearest`.

`exists_i` is false, and the row zero, where `l_i` or `S_i` is not above zero.

`nnLayer.softmaxSumBounds` (fields `W`, `b`, `l`, `u`, `k`) bounds `W exp(d) + b` for `l <= d <= u`: `lo = exp(l)` (down),
`hi = exp(u)` (up), `mid = half(lo + hi)` (down), `rad = half(hi - lo) + half((lo + hi)_up - (lo + hi)_down)` (up),
`c = W mid + b` (down), `r = |W| rad`, `w = (r + (|W| |mid| + |b| + r) (n + 4) 2^-52) + (c_up - c)` (up); `inf = c - w`,
`sup = c + w`. At `nearest` it is CORA.cpp's `aux_box_image`.

The layer kind `conv` is ONNX's Conv of the input `(C, H, W)` in C order (CORA.cpp's `Layer::conv2d`): `kernel` is the
`(out, C / groups, kh, kw)` kernel as an `out` by `C / groups * kh * kw` matrix, `kshape` is `[kh, kw]`, `stride`, `dilation`
(default `[1, 1]`), `pads` (top, left, bottom, right; default zero), `groups` (default 1) and `b` (one entry per output
`(out, Ho, Wo)`). It is `Layer.linear` at the stencil matrix (`Layer.conv`'s `tapMat`, the taps on a pad dropped): each entry a
stored weight or zero. The kind `convTranspose` is ONNX's ConvTranspose (CORA.cpp's `ConvTranspose2d`) onto the image `output`
`(C, H, W)`: the fields describe the convolution from `output` back to the layer's input, with `kernel` of shape
`(in, C / groups, kh, kw)`, any `stride`, `dilation`, `pads` and `groups`, an output padding being part of `output`; `b` has one
entry per entry of `output`. It is `Layer.conv2dTranspose` (`conv2dTranspose_encloses`), `Layer.linear` at the transposed stencil
matrix; fixtures 15920-15922. A residual Add of two branches with shared factors (CORA.cpp's `AddLayer`) is `zonotope.exactPlus` with `k`
the earlier branch's generator count.

The linear layers of CORA.cpp's NN port (CORA.cpp#290) are layer kinds too, each the map CORA.cpp builds:
* `elementwiseAffine` (`scale`, `offset`, one entry or one per input): `Layer.elementwiseAffine`.
* `batchNorm` (`scale`, `offset`, `mean`, `var` per channel, `epsilon`, `input` `(C, H, W)`, `p`): CORA.cpp's fold
  `factor = scale / sqrt(var + epsilon)`, `bias = offset - mean factor` (rounded up), then `Layer.batchNorm`.
* `avgPool` (`pool`, `input`, `stride` (default the pool), `pads`): the depthwise `conv` of `1 / (kh kw)` (rounded up).
* `lipLinear` (`W`, `b`, `lambda`): row `i` of `W` and `b` divided by `max(|W_i| 1 / lambda, 1)` (rounded up), then `linear`.

The last three enclose the folded map, not the exact one; `check_sound.py` compares with the exact map to a relative `2^-40`.

`neuralNetwork.evaluateGraph` (fields `layers`, `Z`; reply `Z`) is CORA.cpp's `ZonoNet::forward` on a graph network: one
zonotope per output, whose generators are a prefix of one list of factors, and the radii of an interval center as its error box
`E`. Layer `k` reads its `source` (CORA.cpp's index: `-1` the input, `j` the output of layer `j`; by default `k - 1`), and in order:

1. `mtimes W` of the source's zonotope, `plus` the bias (`Zonotope.point b`, no generators), then zero generators up to the
   generators of the output before (`aux_rows_to`).
2. Each residual (`source`, `R`, the identity without `R`): `mtimes R` of its zonotope, its generators added to the first ones
   (`addDown`, the gaps in `E`; `aux_add_rows`, `Zonotope.exactPlus` at the residual's count) and its `E` to `E`.
3. The `activation`: `identity`, or `relu`, `sign`, `floor`, `square`, `sigmoid`, `tanh` as an activation layer (the box, the
   diagonal slope map, the box `[offset - error, offset + error]` centered: `m = half(lo + hi)`, `r = max(hi - m, m - lo)`).
   `sigmoid` and `tanh` (`k`) have the lines of `nnLayer.relaxation` at `method` `bounds`. Or `product` of the halves
   `[a; b] -> [a b; 0]` (`p`, `tiny`): the slope map `[diag c_b, diag c_a; 0, 0]` and `nnLayer.productLine` per pair on the set
   itself, with `rho = max(E.sup, -E.inf)` the radii and the margin `(2 (q + 2) + 16) 2^-52` at `q` generators.
   With `slots` `all` (the default) the box becomes one generator per neuron after the others (`Interval.zonotope`); with
   `none` its center goes to `c` and `[-r, r]` to `E` (CORA.cpp's `num_approx_err` at `inf` and at `0`).
4. The activations of a softmax (`GraphAct.elementary`, `GraphAct.elementary_images`): `exp` (`k`, `p`, `tiny`),
   `reciprocal`, `cube` and `inverse` (`p`), with the lines of `nnLayer.`. A layer of `reciprocal`, `cube` or `inverse`
   without residuals whose source is `exp`, `cube` or `relu` also cuts its box to the image of the source's output box
   (`aux_range`, `aux_box_image`; `widenedImage_encloses`), at the margin `(n + 4) 2^-52` of a source of `n`. The request
   is refused where a box leaves the domain of a line (`GraphNet.inDomain`: `exp`'s upper bounds at most `2^k / 2`,
   `inverse`'s lower bounds above zero). Fixtures 16220 to 16223.

The first cut of CORA.cpp's options: no splits or alpha slopes, and slots all or none. At `nearest` every
rounding gap is `+0`, `E` stays zero without an interval center, and the result is CORA.cpp's. A dot product `a . b` is a
`product` layer followed by a sum, MaxPool `max(a, b)` the layer `relu(a - b)` with `b` as a residual of the next.

`neuralNetwork.rootCheck` bounds the box `[lo, hi]` once by that zonotope, with a generator for each input whose radius is above
zero and the others in `E`. `verified` is true where each polytope `A_p y <= b_p` of `K` rows has a row whose lower bound over the
output's zonotope is above `verified_margin` (at least zero): then no input of the box has an output in a polytope.

`neuralNetwork.evaluatePoint` is the network itself at a point, its activations given by name: `identity`, `relu`, `sigmoid`
(`1 / (1 + exp(-z))`), `tanh`, `exp`, `sin`, `cos`, `reciprocal` (`1 / max(z, 1)`), `square`, `cube` (`(z z) z`), `sign`, `floor`
or `product` (`[a; b] -> [a b; 0]`). Four more are served: `inverse` (`1 / z`, `z > 0`), `softplus`
(`log(1 + exp(z))`, any `z`), `root` (`sqrt(z)`, `z >= 0`) and `inv_sqrt_root` (`1 / sqrt(z)`, `z > 0`). Outside it
there is no box, and `isCounterexample` is `false` (`GuardedName.range_mem`; fixtures 18755 to 18757). Per layer `z = W h`, the products summed from the last entry, then `+ b`, then each
residual in turn, then the activation. The exact output of the network lies in the box `Y`; at `nearest` both ends are the
machine's value, CORA.cpp's bit for bit. `k` (default 12) is the reduction depth: exponentials take arguments up to `2^k / 2`.
`neuralNetwork.isCounterexample` is `true` where `x` lies in the box of a case and `A_p y <= b_p` holds of every output in `Y` for a
polytope `p` of that case. At a guaranteed dtype that proves the network violates the property, whatever search found `x`.

`neuralNetwork.combineVerdicts` is the verdict from the answers of the steps in their order: the first `unsat`, or the first `sat`
whose point passes the confirm check, else `unknown`. The check rounds the point to binary32 and moves it into the box of a case, if
it is no farther outside than the rounding of the ends; the moved point has to be a counterexample, and is the reply. An `unsat` is as
sound as the step that answered it, a `sat` needs no step to be sound. A step in `chunks` has the answer of its first chunk that is
not `unsat`; if there is none, it is `unsat` only if the chunks hold every case.

`neuralNetwork.windowBounds` bounds neurons of the last convolution of a chain with ReLUs between, each on its receptive
field. Every entry of `windows` names a pixel and some channels. From the last layer back, the pixels that the layer reads
are listed, sorted, each once, and padded with `null` to the widest window of the request (`pixels`, the input's list first).
A layer's weights, biases, `l`, `u`, and `x`, `r` are gathered at these slots, channel by channel, zero in an empty slot; then the
unit rows `e` and `-e` go back through that net (`CrownNet.alphaBound`, `steps` of Adam from CROWN's own slopes).
`CrownNet.window` checks that every weight that reads outside of its window is zero. The bounds hold for each point of the box whose ReLU
inputs lie in `l`, `u`. At `nearest` they are CORA.cpp's bit for bit.

`neuralNetwork.evaluateTaylm` (fields `layers`, `x`, `poly_method`, `regression_error`; reply `Y`) is CORA.cpp's
`NeuralNetwork::evaluate_taylm`: the network on one Taylor model per input (`x`, each in the `T` form of `taylm.*`, all over the
same variables), each layer a `SoundLayer` applied in turn:

1. `linear` (`W`, `b`), `Layer.affineTaylm`: output `i` is `x_0.times(W_i0)`, then `.plus(x_j.times(W_ij))` for `j = 1, ...`,
   then `.plus(b_i)` (`Taylm.scale`, `Taylm.plusMerged`, `Taylm.plusScalar`; CORA.cpp's `aux_affine`).
2. `relu`, `sigmoid` or `tanh` (`k`), `Layer.activationTaylmFit`, per neuron (CORA.cpp's `aux_neuron`): the bounds `[l, u]` of
   its model (`Taylm.boundsMono`, `taylm.interval`), the fit `c` and its error `d` on them, then
   `constant(c_0).plus(fromRange(-d, d))` and `.plus(x.power(k).times(c_k))` for `k = 1, ..., top` (`Taylm.constSparse`, no term
   for a zero; `Taylm.fromRange`; `Taylm.powBinary`). At order 1 (the default) the fit is the line of `neuralNetwork.evaluate` at
   the `poly_method` (`singh`; `regression` with `regression_error` `bracket` or, for the sigmoid, `extremum`):
   `c = [offset, slope]`, `d = error`. At order 2, for `relu` at `singh` only, it is `reluSinghQuadRelaxation`, the parabola
   `a (x - l)^2` with the error from the closed-form vertex value, and `top` is 1 where its `x^2` coefficient is a certified zero
   (ReLU linear on the box). `order` is a number or one per neuron, read as CORA.cpp's `aux_orders` reads it.

Sound by `Layer.affineTaylm_encloses`, `Layer.activationTaylmFit_encloses` and `reluSinghQuadRelaxation_encloses`, which
compose (`NeuralNetwork.enclose_outer`). At `nearest` the error boxes stay zero and the result is CORA.cpp's once it takes the
order-1 line from `aux_line` and the closed-form order-2 error (CORA.cpp request note of batch 7). Not served: sigmoid or tanh
at orders of 2 and more, ReLU at 3 and more, the other activations and poly methods.

The Taylor-model ops (`taylm.*`, `Ops/TaylmOps.lean`): a model is `{"vars", "maxOrder", "terms":
[{"c", "e"}], "rem"}`, its terms in CORA.cpp's map order; a reply adds the error box `Ierr`, which a request may carry and is then read (none is zero).

| op | fields | definition; reply |
|---|---|---|
| `interval` | `T`, `method` (`int`, `bnb`, `bnbAdv`, `bernstein`; default `int`), `eps` (default `2^-10`), `fuel` (default 100000) | `Taylm.boundsMono`, `Taylm.optBnbInPlace`, `Taylm.optBnbAdvAppend`, `Taylm.optBernsteinTensor` (`optBnbInPlace_mem` and its siblings), in CORA.cpp's order, bit for bit at `nearest`: the monomial bounds, branch and bound without and with the re-expansion of every box, or the Bernstein coefficients (at most 20000). Any `eps` is sound; a search that needs more than `fuel` steps is an error; `I`. Every dtype |
| `reexpand` | `T`, `m`, `r` | `Taylm.reexpandMerged` (`reexpandMerged_outer`): the model at `m + r s`, equal monomials merged and exact zeros dropped, CORA.cpp's bit for bit at `nearest`. An error unless every `abs m + abs r` is at most 1, rounded up; `T`. Every dtype |
| `sum`, `prod` | `T`, an array of models of one number of variables | `Taylm.sumMerged`, `Taylm.prodMerged` (`sumMerged_outer`, `prodMerged_outer`): the models added or multiplied from the first to the last, each product at the running order; `T` |
| `trace` | `A`, a square array of rows of models | `Taylm.traceMerged` (`traceMerged_outer`), `sumMerged` of the diagonal; `T` |
| `det` | `A` | `Taylm.detMerged` (`detMerged_outer`), CORA.cpp's Laplace expansion along the first row (`A_00 det M_0`, then `plus` / `minus` of `A_0j det M_j`); `T` |
| `sin`, `cos`, `tan`, `exp`, `log`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `sqrt` | `T` | `Taylm.elemLagrange` (`elemLagrange_outer`): `Taylm.composeLagrange` and the remainder added; `T`. An error where the function is not certified smooth on the hull of the expansion. Every dtype |
| `rdivide`, `mrdivide` | `T` and `Q` (`T / Q`), `T` and `s` (`T / s`), or `s` and `Q` (`s / Q`) | `Taylm.rdivideLagrange` (`rdivideLagrange_outer`: `T` times the model of `1 / Q`), `Taylm.divScalar` (`divScalar_outer`), the model of `1 / Q` scaled by `s`; `T`. Every dtype |
| `affine` | `I`, a bounded box | `Taylm.affine` (`Taylm.affine_contains`), CORA.cpp's `from_interval` at order 1: `mid + rad a_i` per coordinate, `rad = max(hi - mid, mid - lo)`, zero terms left out; `Y`, one model per coordinate |
| `evaluate` | `f` (a tree as in `nonlinearSys.*`, on `{"x": i}`), `x` (one model per variable), `p` | `DynExpr.evalTaylm` (`evalTaylm_encloses`), CORA.cpp's `Taylm::evaluate`: `plusMerged`, `minusMerged`, `timesMerged`, `uminus`, `powBinary`; a divisor of at most one term whose range is a point: `scale` by its reciprocal; else `fromRange` of the operation on the operands' `boundsMono`. An error where that range is not certified regular, for `sqrt` also at a lower end `0`, for `exp` at a dtype without its own exponential; `T`. Every dtype |
| `fromZonotope` | `Z`, `maxOrder` | `Zonotope.taylm`, exact (`Zonotope.taylm_exact`): `T`, per coordinate the center and one linear term per generator, zero coefficients kept; the box of `Z` in `Ierr`. Every dtype |
| `rangeTrig` | `I` (`{inf, sup}`), `cosine`, `p` | `Taylm.rangeTrig` (`Taylm.rangeTrig_mem`), CORA.cpp's `trig_over_peaks`: per coordinate the range `R` of the sine, or the cosine, by its values at the ends and the peaks between them. Every dtype; fixture 15917 |
| `rangePow` | `I`, `j` (0 to 4096) | `Taylm.rangePow` (`Taylm.rangePow_mem`), CORA.cpp's `power_by_squares` at an exponent from 0 on: `R`. Every dtype; fixture 15918 |
| `fromInterval` | `I` (`{inf, sup}`), `maxOrder` | `Interval.taylm` (`Interval.taylm_contains`): `T`, per coordinate the center and its radius `max(sup - c, c - inf)`, zero coefficients kept. Every dtype; fixture 15885 |
| `fromPolyZonotope` | `P`, `maxOrder` (default 6) | `PolyZonotope.taylmCora`, CORA.cpp's `from_poly_zonotope`. The variables are `1 a_j` for the factors, then one per independent generator. The monomial of each dependent generator is `1 a_k^E_kl` by `timesMerged` and `powBinary`, and coordinate `i` is `c_i` plus `G_li` times each monomial plus `GI_ji` times each `a_(p+j)` (`scale`, `plusMerged`, left to right), the error box joined; `T`, one model per coordinate, which hold `P` (`PolyZonotope.taylmCora_contains`) |
| `polyZonotope`, `conPolyZono` | `T`, an array of models of one number of variables | `Taylm.polyZonotopeCora`, CORA.cpp's `poly_zonotope`: the terms of degree at least 1 as generators, the constant terms and the midpoints of the remainders in the center, the radii as independent generators, then CORA's constructor (zero generators dropped); `P` on the identifiers `1..k`; `cPZ` the same without rows (`PolyZonotope.conPolyZono`). Both hold the models (`Taylm.polyZonotopeCora_contains`) |

`Taylm.composeLagrange` is CORA.cpp's `priv_compose`: around the constant term `c`, the series
`sum_k a_k (T - c)^k` up to the model's order with the centers of the coefficients at `c`, and the
Lagrange remainder `a B((T - c)^(N+1))`. Here `a` is the coefficient `N + 1` over the hull of `c` and the
range of `T`, and `B` the monomial bounds of the power formed at the order `2N`. The coefficients are
`Taylm.taylorCoefRange`, CORA.cpp's `priv_taylor_coefficients`: the ranges of the closed forms of the
derivatives (`sin`, `cos`, `exp`, `log`, `sinh`, `cosh`, `1 / x`) and the recurrences of `tan`, `tanh`,
`asin`, `acos`, `atan`.

At `nearest` they agree with CORA.cpp bit for bit (fixtures 10600-10702, built and run by CORA.cpp; 15782-15805 at guaranteed dtypes). At a
guaranteed dtype three terms are added that vanish at `nearest`: the distance of a coefficient from the
center of its interval times the range of the power, an enclosure of `pi` (`Interval.piRange`), and both roundings
of every constant and running product. The result is an enclosure (`Taylm.elemLagrange_outer`). A model
outside a function's domain (`log`, `asin`, `acos`, `tan`, the divisor) is an error, as in CORA.cpp.

`sqrt`'s coefficients are CORA.cpp's `aux_sqrt`: `C(1/2, k) k!` the running product of the
`1/2 - (i - 1)`, the power `x^k` the running product of the ends from `1`, the range
`[sqrt(hi) / hi^k, sqrt(lo) / lo^k]` (`[sqrt(lo), sqrt(hi)]` at `k = 0`) times that factor, then
times `1 / k!` (fixtures 10857-10874, and 1200 random cases at orders 1 to 15; a hull that reaches
`0` is an error, as in CORA.cpp). The bounding methods `bnb`, `bnbAdv` and `bernstein` of `interval`
and `reexpand` are in CORA.cpp's order (fixtures 15851-15870). Not served: the method `linQuad`.

The network forms of CORA.cpp's port:

* `nnLayer.generatorReduction` is CORA's `nnGeneratorReductionLayer`. Each generator's length is
  `sum_i |g_i|`, summed in order and rounded up. The generators are ranked by it ascending, ties in
  index order (a stable sort, CORA.cpp's `argsort`). The first `maxGens - n` stay, and the rest become
  the diagonal box of their absolute row sums, summed in rank order (`Zonotope.reduceBy`), after the
  kept ones. The center and `E` are kept. With at most `maxGens - n` generators the set is returned
  unchanged; `maxGens < n` is an error. CORA keeps the shortest generators, not the longest.
* `neuralNetwork.normalForm` fuses each run of linear layers between two activations, as CORA.cpp's
  `normal_form` does: `W_k W` and `W_k b + b_k` (`WeightAcc.pushLinear`, sums nested to the left).
  An elementwise affine layer scales the rows, and an identity layer is dropped. The boxes are the
  products' enclosures, one point at `nearest`.
* `nnLayer.groupSort` compares with `le`, so two zeros of different sign keep their order.
* The bound and gradient passes read a network as CORA.cpp's list of layers, each `W`, `b` and its
  activation. They support ReLU and the identity only. A layer is `linear W b`, then the ReLU's box
  `[max(l, 0), max(u, 0)]` and its derivative `[l > 0, u > 0]` (an `IntervalChain`).
* A linear map takes the midpoint through `W` and the radius through `|W|`, as CORA.cpp's interval
  passes do. `propagateBounds` returns `bounds` unchanged when layer `i` is no ReLU, has no bounds,
  or no ReLU follows it.
* `backprop` multiplies each lower (upper) gradient bound by the derivative at the lower (upper)
  pre-activation, then applies `W'` at the midpoint and `|W|'` at the radius.
* `sensitivity` builds the Jacobian from the output back, `((D_K W_K) D_(K-1)) ...` times `W_1`
  (left-nested products).
* Not served:
  * sigmoid and tanh. CORALean's sigmoid enclosure takes its two ends from two different formulas,
    so neither end is CORA.cpp's value at `nearest`.
  * sigmoid and tanh in `computeFGSMAttack` and `backpropZonotopeBatch`, for the same reason.

The zonotope batch backpropagation, FGSM and the structure ops (batch 9):

* `backpropZonotopeBatch` runs `neuralNetwork.evaluateGraph`'s forward pass on the chain, every
  approximation error a generator (CORA.cpp's `ZonoNet::forward` without an interval center). The
  slopes of each ReLU are the line's at the bounds of its input set (`reluRelaxation reluSlope`).
* Its backward pass, as CORA.cpp's `aux_reverse` with the lines held: `m .* g` at a ReLU, then
  `W' g`, each sum nested to the right. The center's gradient and every input generator's are one
  pass each. The error generators' columns of `gG` stop at their layer, so only the first `h`
  columns of the input are returned. Not served: `exact` (CORA's `exact_backprop`, the lines'
  derivatives in their bounds and the clamps), the interval center (`num_approx_err` below the
  widest layer, the radius gradient `grad_dr`), and sigmoid or tanh.
* `computeFGSMAttack` is `x + epsilon sign(g)`, MATLAB's `sign` (`Interval.signCora`, `0` at `0`).
  `g` is the point backpropagation of `softmax(y) - t`. The softmax is CORA.cpp's
  `Tensor::softmax`: `e = exp(y - max(y))`, then `e ./ sum(e)` (`softmaxLossDer`). At `nearest` `exp`
  is libm's, so `z` is one point. Not served: CORA's other loss derivatives (an arbitrary function
  handle) and CORA.cpp's `mask`. A batch is one request per row.
* `getInputNeuronOrder` follows CORA.cpp: `inputSize` is `[C, H, W]`, a pixel is `y W + x`, and a
  channel's pixels follow the previous channel's. The snake differs from MATLAB's column-major one.
  CORA.cpp ranks by the mean absolute sensitivity, CORALean by the sum. The two orders agree except
  where two sums differ but their quotients by the output count round equal; the fixtures avoid it.
* `getNumNeurons` counts CORA.cpp's fused layers, `{W, b, activation}`. CORA counts its activation
  layers as layers of their own, so its list repeats each hidden width.
* `prepareForZonoBatchEval` follows CORA: a finite `numInitGens` is the input's generator count as
  given. CORA.cpp's `ZonoNet` caps it at the input width, so the two agree for `numInitGens` at
  most `n` or `inf`. Generator reduction layers are not served.
* `IntervalChain.fwd`, `backprop` and `sensitivity` run their stored passes (`step_fwdImpl` and
  its siblings, `@[csimp]` by `IntervalChain.fwd_eq_impl` and its siblings): every layer's boxes
  are materialised, so the time no longer grows exponentially with the depth. The values are the
  same bit for bit.
* Not served in batch 9: `computeReducedNetwork` and `evaluateConZonotope` (served in batch 10
  below, in part).

The weights, the orders, the system and the explanation of a network (batch 10):

* `castWeights` is `roundToScalar` at `nearest` of the request's dtype: the dtype is the target
  of the cast, so the inputs are read exact and off-grid, as `roundTo` reads them.
* `generateRandom` and `initWeights` take CORA.cpp's draws as inputs: `Rng::uniform` is
  `u (hi - lo) + lo` of a unit `u` in `(0, 1]`, so a caller draws the units at `[0, 1)` (the same
  stream) and sends them. `Rng::normal` takes two units per pair (and two for an odd last one), so
  the units of `n` normals are `n` rounded up to even. The scale of shi multiplies the radius
  before the cosine, as CORA.cpp's does. The draws of MATLAB's `rand` and `randn` are not modeled.
* `refine` ranks the layers by the rounded 2-norm (`sqrtUp`, the machine's at `nearest`) and the
  neurons by the heuristic, the earlier layer and neuron on ties, as CORA.cpp's sort does.
* `nonlinearSysDT` serves ReLU and identity layers; sigmoid and tanh are not served (as in the
  other passes).
* `explain` serves CORA's `standard` method with the order given (`getInputNeuronOrder` serves the
  orders). The linear layers' zero generators of the bias are dropped before the box test, as
  CORA.cpp has none. Not served: `abstract+refine` (the FGSM `mask` and the random rates) and
  the timeout (a wall clock).
* `computeReducedNetwork` serves ReLU chains with static buckets: the bucket `0`, CORA.cpp's
  interval arithmetic, its bisection of the tolerance (`2000` rounds at most) and the reduced
  layers' sets at the regression line. Not served: dynamic buckets (a shuffle by `mt19937_64`),
  input compression, and the other activations.
* `evaluateConZonotope` serves a zonotope without constraints and the box bounds. Not served: a set
  with constraints (`pinv` and the null space of `A`, linear programs for the factors' ranges) and
  `boundApprox` false (two linear programs per neuron); neither is in CORA.cpp's order.

The shi weights from normals and the regions of a ReLU's polynomials (batch 11):

* `initWeights` at shi takes CORA.cpp's standard normals (`normals`) and scales them afterwards, as
  CORA's `normrnd` does: only a product by `sqrt(c) / n` is left, no `log`, `cos` or `sin` of a
  platform's libm. `draws` (Box-Muller with the scale inside the radius) stays served.
* `findRegionPolys` serves the ReLU, whose fit takes only arithmetic and `sqrt`. Every step
  but the error is CORA.cpp's, in its order: the halving of the region's upper end from below and of its
  lower end from above (the error computed again on the fit there, as CORA calls
  `computeApproxError`), the orders `k - 1` down to `0` from below. A region that cannot be
  closed is CORA's `notConverged`. Not served: sigmoid and tanh (`exp` and `tanh` at every sample
  point of the error) and the outer regions, which are the request's own.

`neuralNetwork.backwardBound` (fields `layers`, `x`, `r`, `C`; reply `lower`, a column) is CROWN's backward bound, CORA.cpp's
`priv_backward_lower`: a lower bound of every row `C_q` on the outputs over the input box `|x' - x| <= r`. A layer is
`{"kind":"linear","W","b"}` or `{"kind":"relu","l","u","alpha"}`, a ReLU with the box `[l, u]` of its inputs (the forward pass's
record; the bound is sound when every input lies in its box) and, optionally, the slopes `alpha` of its crossing neurons.

* **The ReLU's lines** (`crownReluLines`, `crownReluLines_holds`): the identity where `le(0, l)`, zero where `le(u, 0)`. Otherwise the
  line `a t` below, with `a = alpha_i` clamped into `[0, 1]` (without `alpha`: 1 where `ltStrict(-l, u)`, else 0). Above, the slope
  `s = divDown(u, subUp(u, l))` at the offset `max(subUp(max(l, 0), mulDown(s, l)), subUp(max(u, 0), mulDown(s, u)))`.
* **CORA.cpp's offset** is the first of the two alone. On about a third of random boxes the second is larger by an ulp, and there
  CORA.cpp's line passes below `relu(u)` (fixture 9529).
* **The pass**, from the last layer to the first, with `nu` the row and `c` the constant (from `0`):
  1. a ReLU, with `p = max(nu, 0)` and `q = min(nu, 0)`: `c = (c + p . b_l) + q . b_u`, then the row `p_i s_l,i + q_i s_u,i`;
  2. a linear layer: `c = c + nu . b`, then the row `W' nu` (entry `j` the sum over `i` of `nu_i W_ij`);
  3. at the box: `(nu . x - |nu| . r) + c`.

  Every sum nests to the right; the row and the constant round down.
* **The rounding's slack**: beside the row the pass carries its gap, the row rounded up less the row rounded down. A ReLU charges
  its own gap at `max(|l|, |u|)` and the gap it receives at the bound of `|relu|` between its lines; a linear layer passes the gap
  through `|W|` and charges it at `|b|`; the box charges it at `|x| + r`. The answer is the value less the slack (`subDown`).
  At `nearest` every gap is `+0`, and the answer is CORA.cpp's bit for bit (`Float.CrownNet.backwardBound_le` is the theorem).
* **An ascent** (`steps`, with `alpha` absent): the best bound along Adam's steps on the lower slopes from CROWN's own, CORA.cpp's
  `priv_backward_alpha`. Reply `lower` and `steps`, per row and step the `gradient` that it takes, its `slopes` (one column per ReLU
  layer each) and the bound `lower` there. The slopes do not check the gradient: Adam divides by the gradient's own size, so one
  that is wrong by a factor gives nearly the same slopes, and a slope held at 0 or 1 shows nothing. `lower` is the largest of the steps' bounds and of the bound without a step. `beta1_pow` and `beta2_pow` hold the powers of
  Adam's constants from the first on, `adam_floor` what its divisor adds.
* **The bounds of the layers' inputs** (`neuralNetwork.crownBounds`, CORA.cpp's `priv_crown_bounds`): layer by layer, every neuron with
  `l < 0 < u`, none of the first ReLU layer, gets the bounds of its unit rows through the layers before, met with `l` and `u`; where
  they turn empty it keeps its own. The first `carry` neurons of a layer are passed on as they are. `windows`: each neuron on its
  receptive field, on chains of ReLUs alone. CORA.cpp's memory and time limits are not part of it.
* **Products, softmaxes and smooth layers** (both ops, CORA.cpp's `priv_backward_lower` with `product_mix` and `softmax_lse`): `exp`,
  `reciprocal` and `cube` have the two parallels of their relaxation at `l`, `u`. A `product` multiplies the halves of the entries
  after the carried ones and leaves zeros in the second half. Its line is the one of the operands' set `Z`, and with
  `product_start` and steps each row takes the line mixed with McCormick's planes, two entries of the slopes. A `softmax` is `exp`,
  the sums `W e + b` and their reciprocals in one layer: a row below zero goes along the upper line of the log-sum-exp straight to
  the arguments of `exp`. In `crownBounds` every neuron of these layers is bounded, a product's operands only with
  `product_start`, and of operands with equal rows of `W` and `b` one is bounded and the others take its bounds. A softmax replies
  two pairs of bounds.
* `check_sound.py` evaluates the exact network at the corners, the center and some points of the box.

An activation layer on a zonotope `(c, G, E)` of dimension `n` computes, in this order:

1. The box of the set: `lo_i = (c_i - r_i) + E.inf_i`, `hi_i = (c_i + r_i) + E.sup_i` with `r_i = sum_j |G_ij|` summed up
   (`Zonotope.interval`); at `nearest` all roundings are to nearest and `E = 0`.
2. The relaxation per neuron over `[lo_i, hi_i]`: `lambda`, `offset` and `error` (below).
3. The map `diag(lambda) * Z`: `c' = lambda c`, `G' = lambda G` (`Zonotope.mtimes` of a diagonal matrix; the
   products with the zero entries are exact), `E' = 0` at `nearest`.
4. The box `[offset - error, offset + error]` (`Relaxation.box`: `subDown`, `addUp`), as the zonotope of a box: center
   `m = half(lo + hi)`, one diagonal generator per neuron of radius `max(hi - m, m - lo)` rounded up
   (`Interval.zonotope`), also for `error = 0`.
5. `plus`: `c'' = c' + m` (`addDown`), the generators appended after the `h` generators of `G'`, the
   diagonal block last (`Zonotope.plus`).

A linear layer is `mtimes W Z` (`c' = W c`, `G' = W G`, each entry a left-to-right dot product, the products and
sums rounded down) and `plus b` (`c'' = c' + b`). A polynomial zonotope runs the same layers through its own
`mtimes` and `plus`: `c`, `G`, `GI` scale and the box of step 4 goes to the error box `E` of the polynomial zonotope
instead of to generators, which the next linear layer wraps (`Interval.mtimes`).

`errorForm: "GI"` is CORA's `add_approx_error_to_GI`. Step 4 gives the box as a zonotope (center `m`, one diagonal generator per neuron),
and step 5 is `Zonotope.ofIndep` of it summed in. So `GI' = [GI scaled by diag(lambda), D]` with the diagonal `D` of the radii,
`c'' = c' + m`, and the error box `E` of the input scaled by `diag(lambda)` stays in `E`.
`D` has one column per neuron, also where the radius is zero, where CORA drops the column.
The next linear layer then maps the generators and not a box. A zonotope has no error box: `errorForm` on `Z` is an error.

`neurNetContrSys.` (`Ops/NeurNetContrSysOps.lean`), `reach`, `reachPoly`, `reachSwitched`, `verifyReach` and `verifyReachPoly` at every dtype, `verify` at `nearest` only:

| op | fields | float definition |
|---|---|---|
| `neurNetContrSys.reach` | `n`, `m` (network outputs), `mExt` (external inputs, default 0), `f` (the plant's tree over `x_i`, `u_j`, `j < m + mExt`, the first `m` driven by the network), `p`, `layers`, `poly_method`, `X0`, `U` (optional), `dt`, `tFinal`, `timeStep`, `taylorTerms`, `zonotopeOrder`, `linearStep`, `enlarge`, `fuel`, `sets` (optional) | `NeurNetContrSys.reachTreesFloat` (`FloatHessModel.reachClosedLoopFloat` on the plant's trees); `timePoint`, the state sets at the ends of the periods `1 ... tFinal / dt`; with `sets: true` also `timeInterval` and `stepPoint`, the state sets over and at the end of every step |

A period is `N = dt / timeStep` steps, and there are `tFinal / dt` periods; both quotients are natural numbers. Doubles such as
`0.1` and `0.01` have no such quotients. Then `timeSteps` (column) replaces `timeStep`: the step sizes of a period, whose sum must be
`dt` exactly. `lastSteps` (column) are the step sizes of what is left of `tFinal` after `⌊tFinal / dt⌋` whole periods, and must sum to it
exactly (`Reach.periods`). Any such sizes are sound; CORA.cpp takes the differences of the rounded multiples `fl(j h)`, which are doubles.
Per period:

1. The network on the state set `X` without its all-zero generators (as CORA.cpp's `evaluate_with_input` sees it), the layers
   as `neuralNetwork.evaluate`, every all-zero generator of the image beyond those of `X` dropped.
2. The joint set `[X.c; U.c]` with the generators `[X.G 0; U.G]` (`NeurNetContrSys.appendU2X`, CORA's `aux_appendU2X`),
   `none` if `U` has fewer generators than `X`.
3. `N` steps of `nonlinearSys.linReach` at `errorBound: "loop"` on the plant extended by the network's output (derivative zero).
   The first step starts from error 0, the others from the error of the step before; each end set is reduced to order
   `zonotopeOrder` (Girard, as `post`).
4. The projection of the last set to the first `n` coordinates. The sets of `timeInterval` are those of the steps,
   reduced to order `zonotopeOrder` and projected likewise.

The soundness theorem is `NeurNetContrSys.reachTreesFloat_outer`: every zero-order-hold run on `[0, tFinal]` of the plant the trees
denote, under the exact network and any external input in `U` that varies in time, is in `timeInterval` over every
step and in `stepPoint` at its end. The layers are `linear`, `relu`, `leakyRelu` (`alpha` at most 1), `sigmoid`
and `tanh`; other kinds are refused. Fixtures 12900–12904 (guaranteed), 3580–3589, 12515 and 12950–12954 (`nearest`); with a rest 15102.

The joint set holding `[x; N(x)]` is proved of the layers the op serves (`NeurNetContrSys.joint_mem`: the linear and the activation layers keep the generators of their argument in front, `Layer.Tracks`); `reachClosedLoopFloat_outer` holds for `NeurNetContrSys.joint`, the joint set this op uses (the state set's zero generators dropped by `compactZeros`, the image's past the state set's by `compactZerosFrom`).

| op | fields | float definition |
|---|---|---|
| `neurNetContrSys.reachPoly` | `n`, `m`, `mExt`, `f`, `p`, `layers`, `poly_method`, `regression_error`, `U`, `taylorTerms`, `zonotopeOrder`, `enlarge`, `fuel` as for `reach`; `X0` (polynomial zonotope), `timeSteps` (column: the step sizes of one period), `periods`, `tensorOrder`, `errorOrder`, `intermediateOrder` as for `nonlinearSys.linReachPoly` | `NeurNetContrSys.reachPolyTreesFloat`; `timeInterval`, `timePoint`: the plant's polynomial zonotopes over and at the end of every step of every period, without identifiers |

`reachPoly` is the loop on polynomial zonotopes. The sampling time is the sum of `timeSteps`, exactly: the last step may be shorter.
`dt` (default that sum), `tFinal` (in place of `periods`) and `lastSteps` are as for `reach`. Per period:

1. The network on `X`: each layer as `neuralNetwork.evaluate` with `errorForm: "GI"`, after each layer the all-zero
   independent generators beyond `X`'s dropped (`PolyZonotope.dropZeroIndepFrom`).
2. The joint set `[X.c; Y.c]`, `[X.G; Y.G]`, `[X.GI 0; Y.GI]` over `X`'s exponents (`PolyZonotope.appendImage`), then
   `construct` in `hashedColumnOrder` and all all-zero independent generators dropped (`nonzeroIndepGens`).
3. One `nonlinearSys.linReachPoly` at `reduce: true` per entry of `timeSteps`, on the plant extended by the network's
   output (derivative zero); the first starts from error 0, the others from the error of the step before.
4. Every set projected to the first `n` coordinates, then `construct` and `nonzeroIndepGens`. The next period starts from
   the projected last end set.

The soundness theorem is `NeurNetContrSys.reachPolyTreesFloat_outer`, for the same runs as `reachTreesFloat_outer`: each is
in `timeInterval` over every step and in `timePoint` at its end. `check_sound.py` integrates runs from points of `X0`.
Fixtures 13800-13803 (guaranteed) and 13820-13824 (`nearest`); 13804, 13805, 13825 and 13826 are
`nonlinearSys.linReachPoly` at tensor order 3.

| op | fields | float definition |
|---|---|---|
| `neurNetContrSys.reachSwitched` | `n`, `nets` (an array of `layers`, one network per advisory), `poly_method`, `regression_error`, `A`, `d`, `b` (the step `x+ = A x + a d + b`), `act` (column: the actuation `a` of each advisory), `comply` (per advisory `null`, or `{lo, hi}` with either left out), `watch` (coordinate the bounds are for, from 0), `X0` (polynomial zonotope), `advisory` (at the start, from 0), `steps` | `SwitchedNetLoop.reachPolyFloat`; `timePoint`, the polynomial zonotopes after every step, and `advisories` |

`reachSwitched` is the loop of ARCH-COMP's VCAS. Per step, from the set `R` at the advisory `i`:

1. The scores `Y = interval(zonotopeFold(nets[i](R)))`, the network as in step 1 of `reachPoly`. The next advisory `j` is the
   first with `ltStrict(sup Y_k, inf Y_j)` for every `k != j`; without one the op answers an error.
2. The actuation, `[lo, hi]` the coordinate `watch` of `interval(zonotopeFold(R))`: `0` if `j = i` and all of it complies
   (`le`); if `j = i` and some of it may (no bound `ltStrict` beyond it), the segment with center `half(act_j)` and generator
   `half(|act_j|)`; else `act_j`.
3. `R+ = A R + ((d a) + b)`: `W = d a + b` first (`Zonotope.mtimes`, `plus`), then `PolyZonotope.mtimes` and `plus` of `W` as
   independent generators. Nothing is reduced and no zero generator is dropped.

The soundness theorem is `SwitchedNetLoop.reachPolyFloat_outer`: a run whose next advisory always has a largest score, whichever
rule breaks a tie, takes the returned advisories and is in the returned sets. `check_sound.py` steps runs from points of `X0`
under the exact networks. Fixtures 13806, 13807 (guaranteed), 13827 and 13828 (`nearest`).

The relaxations, with `f` the activation, `l`, `u` the box, `sig(x) = 1 - 1/(1 + exp x)` (lower) and `1/(1 + exp(-x))` (upper):

* **ReLU** (`reluRelaxation reluSlope`): `lambda = 0` if `u <= 0`, `1` if `0 <= l`, else `u / (u - l)` (`divUp`, `subDown`);
  `gap = max(u - lambda u, -(lambda l))` and `offset = error = gap / 2`.
* **Leaky ReLU** (`leakyReluRelaxation`): `lambda = alpha` if `u <= 0`, `1` if `0 <= l`, else `(u - alpha l) / (u - l)`;
  `gap = max(e(l), e(u))`, `e(a) = max(alpha a, a) - lambda a`; `offset = error = gap / 2`.
* **Sigmoid, `singh`** (`sigmoidSinghRelaxation`, CORA's `computeApproxPoly` with `'singh'` at order 1):
  `d(x) = sig_lo(x) * sig_lo(-x)` with both factors floored at zero and the product rounded down;
  `lambda = min(d(l), d(u))`. Then `lo = f_lo(l) - lambda l` rounded down and `hi = f_hi(u) - lambda u` rounded up.
  The offset is `(lo + hi) / 2` (`addUp`) and the error `max(hi - offset, offset - lo)` (`subUp`).
* **Tanh, `singh`** (`tanhSinghRelaxation`): the sigmoid one at the doubled box `(l + l, u + u)` through `tanh t = 2 sigmoid(2 t) - 1`
  (`Relaxation.ofAffineConj`, doubling by `x + x`), so `lambda = 4 min(d(2 l), d(2 u))`.
* **Sigmoid, `regression`** (`sigmoidRegressionRelaxation`, CORA's `computeApproxPoly` with `'regression'` at order 1):
  `lambda = max(d_lo, min(d_hi, m))`, with `m` the least-squares slope below, `d_lo = sig_lo(l) sig_lo(-u)` (floored at zero,
  rounded down) and `d_hi = sig_hi(u) sig_hi(-l)` (rounded up). The error is the derivative bracket's
  (`Relaxation.ofDeriv`): `lo = f_lo(l) - lambda l + (d_lo - lambda)(u - l)` rounded down, `hi = f_hi(l) - lambda l + (d_hi - lambda)(u - l)`
  rounded up, offset `(lo + hi)/2`, error `max(hi - offset, offset - lo)`.
* **Tanh, `regression`** (`step_tanhRegressionRelaxation`): the same at the doubled box through the conjugation.
* **Sigmoid, `regression` with `regression_error: "extremum"`** (`sigmoidRegressionExactRelaxation`, CORA's
  `nnSigmoidLayer.computeApproxError`): the slope is `m` of `regressionSlope`, unclamped, `E` the sigmoid enclosure. For a box `[a, b]` let
  `U(a, b) = subUp(sig_hi(b), min(mulDown(m, a), mulDown(m, b)))` and `L(a, b) = subDown(sig_lo(a), max(mulUp(m, a), mulUp(m, b)))`: bounds of
  `sigma(t) - m t` on `[a, b]`. The candidate boxes are `[l, l]`, `[u, u]` and then the boxes of the stationary points `t0` and `-t0`, none
  where `le(m, 0)` or `ltStrict(1, nsmulDown(4, m))` (`m <= 0` or `m > 1/4`). `hi` is the `maximum` of `U` over the candidates in this order,
  `lo` the `minimum` of `L`; the offset is `half(addUp(lo, hi))` and the error `max(subUp(hi, offset), subUp(offset, lo))`.
* **The box of the stationary point** `t0 = 2 artanh sqrt(1 - 4 m)` in `[l, u]`. `4m` is the rounded repeated sum `nsmulUp(4, m) = addUp(m, addUp(m, addUp(m, addUp(m, 0))))`
  (`nsmulDown` with `addDown`), not an exact product. `sqrtDown(k, a) = divDown(max(0, a), r)` with `r = sqrtUp(k, a)` (machine root at `nearest`) if `ltStrict(0, r)`, else `0`.
  `tLo = 0` if not `ltStrict(0, subDown(1, neg s))`, else `addDown(A, A)`, `A = atanhDown(64, k, s)`, `s = min(cap, max(0, sqrtDown(k, subDown(1, nsmulUp(4, m)))))`,
  `cap = subDown(1, 2^-52)`. `tHi` is none if not `ltStrict(0, subDown(1, s'))`, else `addUp(B, B)`, `B = atanhUp(64, k, s')`, `s' = sqrtUp(k, subUp(1, nsmulDown(4, m)))`.
  The two ends are taken in either order, as `nearest` can put `tLo` an ulp above `tHi`: with `tHi`, `a = max(l, min(tLo, tHi))` and `b = min(u, max(tLo, tHi))`;
  without it `a = max(l, tLo)` and `b = u`. The box is `(a, b)`, none if `ltStrict(b, a)`. That of `-t0` is the same at `(-u, -l)`, negated and swapped.
  `atanhUp` and `atanhDown` are `half` of `logUp` and `logDown` of `(1 + x)/(1 - x)` rounded the same way; at `nearest` the log is the machine's, elsewhere `k` steps.
* **Tanh, `regression_error: "extremum"`** (`step_tanhRegressionExactRelaxation`): the same at the doubled box through the conjugation.
* **Sigmoid, `curvature`** (`sigmoidRelaxation`): the smaller error of the derivative-bracket line and the slope-zero line; tanh through the conjugation.

The slope `m` of `regression` (`regressionSlope`) is the least-squares slope through the 20 points `x_i = l + i h`, `h = (u - l)/19`.
Here `x_i` is `addDown l (mulDown i h)` and `y_i` the `half` of `addUp` of the two ends of the enclosure at `x_i`.
With `w_i = 2 i - 19`, each an integer formed by repeated `addDown` of `1`, `S` is `addDown(t_0, addDown(t_1, ... addDown(t_19, 0)))` with `t_i = mulDown(w_i, y_i)`.
Then `m = divDown(S, 70 (u - l))`, and `0` where `u <= l`; `lambda` clamps it, so no rounding of `m` matters for soundness.

`Relaxation.tighter` takes the bracket relaxation if `le(error, error_0)`, else the slope-zero one: `lambda = 0`, offset `half(addUp(f_lo(l), f_hi(u)))`, error `max(subUp(f_hi(u), offset), subUp(offset, f_lo(l)))`.
CORA's error is the exact extremum of `sigma(t) - m t` at `l`, `u` and `+-2 artanh(sqrt(1 - 4 m))`, which is smaller: `regression_error: "extremum"`.

`singh` is CORA's relaxation, bar the rounding: CORA's `mu1 = (f(u) + f(l) - lambda (u + l)) / 2`, `mu2 = (f(u) - f(l) - lambda (u - l)) / 2`
are the middle and half-width of the same range of `f(t) - lambda t`. `curvature` is CORALean's tighter one and not CORA's.

Conversions `interval.<class>` and `zonotope.<class>` (`Ops/ConversionOps.lean`):

| op | fields | float definition |
|---|---|---|
| `polytope` | `p` (zonotope, at least one dimension) | `Interval.hPolytope`, `Zonotope.hPolytopeFacets`; `P` |
| `conZonotope`, `zonoBundle` | | `Interval.conZonotope`, `.zonoBundle`, `Zonotope.conZonotope`, `.zonoBundle`; `cZ`, `zB` |
| `capsule` | `k` | `Interval.capsule`, `Zonotope.capsule`; `C` |
| `ellipsoid` | `sigma` | `Interval.ellipsoid`, `Zonotope.ellipsoid`; `E` |
| `simplex` (zonotope) | `p` (Newton steps of the square roots) | `Zonotope.simplex` (`simplex_contains`), CORA.cpp's `n + 1` halfspaces with the normals of a regular simplex; `P` |
| `matZonotope` (zonotope) | | `Zonotope.matZonotope`, the zonotope as an `n x 1` matrix zonotope; `mZ` |

Float rows not served, by reason:

* They build a CORA class that still has no wire format. `Interval`: `affine`, `conPolyZono`,
  `polyZonotope`, `spectraShadow`, `stlInterval`, and the constructor `interval`. `Zonotope`:
  `conPolyZono`, `polyZonotope`, `simplex`, `spectraShadow`, `taylm`, `empty`, `zonotope`, and
  `matZonotope`, a reshape.
* `Zonotope.volume` (`exact`, `alamo`), `Zonotope.rank` and `dH2box` have no float definition: the
  real `Zonotope.volume` is `2^n sum_S |det G_S|` and `rank` is the rank of a real matrix; `dH2box`
  has only the bound `hausdorffDist₂_interval_le`.
* `intervalMatrix.expm`, `expmMixed`, `exponentialRemainder` and `matZonotope.dependentTerms`,
  `expmMixed`, `expmOneParam`, `contains` have only real-layer definitions (`MatExp.expm`, ...,
  `Zonotope.ContainsMat`).

`interval.tan` prints `"-inf"` / `"inf"` on a coordinate whose range may hold a pole. A range `[l, u]`
is bounded only if `cos` is certified of one strict sign at both ends and `u - l`, rounded up, is
below `3.125 <= pi`: a cosine of one sign at both ends of a range shorter than `pi` has no zero
between. The bound is then `tanDown` at `l` and `tanUp` at `u` (`tanDownNeg`, `tanUpNeg` where the
cosine is negative). It was `tanDown(l), tanUp(u)` unconditionally, which gave `inf > sup` over a pole.

`zonotope.zonotopeNorm` is CORA's `zonotopeNorm(Z, p)` (the center is ignored). Every direction `a`
gives the bound `|a.p| / sum_j |a.g_j|` (`Zonotope.zonotopeNorm_le`), the axes and the cross
products of every `n - 1` generators being tried; for `n` independent generators the facet normals
are among them and the value is the norm up to the rounding of the quotients, otherwise it is a
lower bound. `"inf"` is CORA's `Inf` (the minimum over the empty set) and is returned only when
a direction `a` with `a.g_j = 0` for every `j` (certified by the two roundings of each product)
and `a.p != 0` proves that no `g` reaches `p`; a `p` outside the span with no such exact direction
gets a finite lower bound. `Zonotope.zonotopeNormE` is the `Inf`-valued definition of the real layer.

`tensorMultiplication` reads CORA's `options.list`: `perm`, the rows `[i, j, k]` of generator
indices (0-based; an error box that is not zero counts as `n` further generators), `map`, the
combination of each row (0-based) and `C`, the number of combinations. At a guaranteed dtype the
lists must be complete (`TensorLists.isComplete`): every triple exactly once, the rows of a
combination reorderings of one another, at most 12 generators. `M` is the third-order tensor
`{M_1, ..., M_n}`: `n` blocks, each an array of `n` matrices `n x n`, `M{i}(j, k, l)` the entry `(k, l)`
of the `j`-th matrix of block `i`; `Z` has the center `0` CORA requires. Every column is the plain sum
of CORA.cpp's products, `M_ijkl ((g_1j g_2k) g_3l)` over the triples from the last to the first
(`Zonotope.tripleTerms`), at `nearest` bit for bit; the rounding is in the error box.

`underapproximate` gives, per direction `S_i`, the vertices `c +- sum_j sign(S_i . g_j) g_j`, `null`
where `Zonotope.underapproximate` certifies none: the candidate is returned if
`Zonotope.containsPoint` certifies it or its sums are exact (the rounded-down and rounded-up sums
agree, `Zonotope.vertexExact`), so a vertex that rounds is `null`.

Rows of the further classes not served, by reason:

* A certificate or witness CORA has no argument for. `conZonotope`: `minkDiff`, `polytope`; `contains` of a zonotope, a box or a constrained zonotope. `conZonotope`: `center`
  (the real `ConZonotope.IsCenter` is a relation, not a computation) and the box step of
  `approximateBoundsWithGPU` (`Zonotope.intervalOfFactorBounds` has only a real-layer definition). `zonoBundle`: `contains`, `isFullDim`, `encloseTight`, `vertices`, `or`.
* A bound from a linear program, so no direct definition. `polytope`: `compact_` `redundant`, `constraints`
  (`VPolytope.hPolytope` cuts at caller directions, it does not enumerate facets), `hausdorffDist`
  (real only), a true vertex-form `and` (`VPolytope.intersection` is the box of the boxes),
  `le` (no float containment of two polytopes), `volume_` (only `Polygon.volume`, the volume of a
  planar polygon's box), `isequal` of vertex polytopes, and `box`, `interval`, `vertices`,
  `convHull`, `mtimes`, `plus` of a halfspace polytope. `matZonotope.volume`: no float definition.
* A scalar with a proof obligation, a witness or a direction list. `ellipsoid`:
  `isIntersecting`, `volume`, `minkDiff` of two ellipsoids, `polygon`.
* `ellipsoid.enclose`: the outer hull of two ellipsoids is an SDP, an argument of `Ellipsoid.enclose`.
  `ellipsoid.generators` has only the real eigendecomposition, and `empty` no float definition.
* `polygon`: `and` (`Polygon.and` is the box of each pair of boxes), `volume` (the box's area),
  `triangulation` (every vertex triple), `subtract`, `mldivide` (pieces cut to boxes): CORALean's float
  definitions are outer sets, not CORA's polyshape results; `center` (no float centroid), `minkDiff` and
  `quadMap` (not yet), and the boundary methods (`compact`, `removeCollinearPoints`, the `polyshape`
  constructor), which CORALean does not formalize.
* A class without a wire format: `spectraShadow`, and every constructor,
  which CORALean states as a `Set`. `conPolyZono`: `or` (a nonzero slack row, `unionConErr`),
  `quadMap` (the error box absorbed as generators), `minkDiff`, `supportFunc` (a bound `u` of the
  dependent part as an argument), `rescale` (CORA's `contractPoly` as an argument), `isFullDim`
  (a right inverse), the conversions to `conZonotope`, `ellipsoid`, `polytope`, and `interval`'s
  `Interval.conPolyZono`, the point `0` with the box as its error box.
* `linearSys`: the other sets of `reachBackward`, `reachInner`, `verify` (`LinearSys.verifyFloat` takes the reachable-set
  function and the distance routines as arguments), `initReach_adaptive`, `trajectoryError` and
  `linearSysDT`. `nonlinearSys`: the inner algorithms, and tensor order 3 of `reach`.
  `neurNetContrSys`: `alg: poly` (no float step of the plant).
* Hybrid automata: the `flow` basis, flows of `linParamSys`, guards and invariants that are level sets, stays of
  polynomial zonotopes, and `alg: poly` in a location.
  `linParamSys`: `initReach` and `post` of CORA (mapping matrices), a matrix-zonotope `A` after the first window. They take witnesses or tuning records, or return a real-valued
  field (`LinParamSysDT.c`).

## `<class>.build`: the constructed object

CORA.cpp compares its constructors field by field against these ops. The request carries the raw
fields of one object. The reply is the object CORALean builds from them, by its structure or smart
constructor, together with one proven evaluation of it (a point, a support value, a reach step), so
that a swapped or lost field shows. Served for `capsule`, `ellipsoid`, `interval`, `zonotope`,
`conZonotope`, `zonoBundle`, `matZonotope`, `matPolytope`, `linearSys`, `linearSysDT`,
`linearARX`, `transition`, `partition`, `spectraShadow`, `taylm` and `atomicProposition`; the fields
of each are in its handler under
`src/CORALean/Examples/Oracle/Ops/`.

## `floatPrimitives.calls`

The rounded scalars and boxes of the float layer, one call at a time, for CORA.cpp's copies of them
(`priv_float_scalars.h`, `priv_krylov_rounding.h`, `scalar_interval.h`; CORA.cpp#602). `calls` is a list of
`{"f": name, ...}`, the reply `values` has one value per call: a scalar (`"m*2^e"`, `null` for NaN, `"inf"`,
`"-inf"`) or a list. `nearest` only. `f`: `factorial` (`k`, `MatExp.factorialDown`), `power` (`k`, `a`, `powUp`),
`taylorCoeff` (`r`, `k`, `taylorCoeffBounds`, `[lo, hi]`), `remainderBound` (`nrm`, `eta`, `expRemainderBound`),
`corrCoeffLowTight` (`i`), `halved` (`a`, `s`: `half^[s] a`), `normUpperBound`, `smul`, `intervalMatMul` and `matMul`
(`n` by `n` matrices, row-major), `absolute`, `maximum`, `minimum`, `half`, `sum` (`sumUp`), `maximumOver`, and
`plus`, `minus`, `uminus`, `meet`, `times`, `square` on intervals `[lo, hi]` (the box operations of
`Interval` in one dimension).
A call outside its bound theorem's hypothesis is refused: `power` needs `a >= 0`, `taylorCoeff`
`r >= 0`, `remainderBound` `0 <= nrm` with `nrm / (eta + 2) <= 1/2`, `corrCoeffLowTight` `i >= 2`.
Where CORA.cpp deliberately differs and the test stays off: `i = 0` of `corrCoeffLow` (`i - 1` is `-1`, not
`0`), a `0 * Inf` corner (CORA.cpp's dense and interval products take it as 0, CORALean's `mulLo` has NaN),
`half` of a subnormal result (NaN in CORALean, the subnormal in CORA.cpp's `halved`), and the signed zero
(the wire has none).

`floatPrimitives.directed` serves every dtype: `a` and `b` are lists of doubles, and the reply holds
`addUp`, `addDown`, `subUp`, `subDown`, `mulUp`, `mulDown`, `divDown` and `widen` (`[a, b]` as an interval),
one entry per pair, as the functions of `scalar_interval.h` compute them (`DirectedNear.lean`). They are the
least double above and the greatest below the exact result (`addUpNear_isLeastAbove`, ...). `null` is NaN.
`divDown` of a dividend below `2^-900` goes one double down, where CORA.cpp could return a bound that is
none (`divDown_residual_counterexample`).

### `global.exactTime`, `global.linprog` and the programs over a polytope

CORA.cpp's exact time, its simplex solver and its linear programs over a halfspace polytope
(fixtures 11095, 11500-11533). At `nearest` each op answers as CORA.cpp does, in its order. The
solver branches on rounded values, so `hullPrograms`, `factorPrograms` and `compactRows` are
`nearest` only. `global.linprog`, `polytope.programs` and `polytope.boxPrograms`
serve the guaranteed dtypes by checking the solver's answers (`LinProg.certify`, proved by
`LinProg.certify_sound`; `check-axioms.lean` question 10). A lower bound comes from the
multipliers by weak duality, in ℚ, after a repair of the residual on the columns without two
bounds. A point is kept only if it is exactly feasible, and emptiness comes from the multipliers
of a phase-1 program (Farkas). Each is `null` (or `false`) where the check fails. A row that
cannot hold by itself (`0 ≤ b` with `b < 0`, `0 = b` with `b ≠ 0`, the coefficients exactly `0`)
proves emptiness without the solver's multipliers (fixtures 18200-18238).

A guaranteed dtype has no infinity, so
the bounds `lb`, `ub` are rows there (`LinProg.withBoundRows`, `withBoundRows_feasible`: the same
feasible set; a polytope and a box by `ofHalfspaces`, `ofHalfspaces_feasible`), `"inf"`, `"-inf"`
and `null` meaning no bound. Fixtures 11095, 11506-11509 (linprog:
optimal with bounds, equalities, a Farkas certificate, binary32), 11510, 11515-11517 (programs:
bounded, empty, unbounded at `dyadic:24`), 11530, 11533 (boxPrograms) are checked by
`check_sound.py` against the exact program (Fourier-Motzkin over `Fraction`).

With the field
`certify` true the three ops answer from the checked answers at `nearest` too, as CORA.cpp's
`linprog_certify` and the programs built on it do: the exact check needs nothing of the dtype, and
a rational becomes a scalar by checked candidates, the last the rational cut to 53 bits, which a
round-to-nearest scalar meets. `nearest` has the infinities, so there the bounds stay `lb`, `ub` as
the solver reads them (`boxPrograms`: `ofHalfspaces` of the polytope with the box as `lb`, `ub`).

`hullPrograms` with `certify` (`nearest` only) puts a point in a hull only with weights solved
exactly on the solver's support (`inHullCertified_sound`) and drops an extreme point only then, which
keeps the hull (`extremePointsCertified_exact`). Fixture 14932 is a small cloud far from the origin.

Fixtures 12400-12408 (`oracle-unsound`) are linprog of `{3x <= 1, -x <= 0, 0 <= y <= 1}`, whose
largest `x` is 1/3, with bounds, a Farkas certificate and an unbounded cost, then programs,
boxPrograms and hullPrograms (an interior point `(0.2, 0.2)` whose weights no double holds).
Fixtures 12413 and 12414 are the box programs of a polygon and a polytope of a zonotope whose
facets are tilted by rounding: the solver's basis leaves out the facet that pays the residual, and
the repair adds it (`step_repair`, one more row). Fixture 12415 is a cube whose face `x >= -0.6`
tilts toward `y` and `z`: no single row repairs it, a row per column does (`step_extraRows`).

A candidate that is a NaN, or the infinity of the other side, is rejected before the check in ℚ,
which would read its bits as a finite number (`certifyExact_rounded`; fixtures 12606 and 12607: a
cost whose exact value is `1 + 2^-1074`, and one of `2^1200`).

`conZonotope.factorPrograms` takes `certify` too (`nearest` only). The programs are the factor
polytope's, `A x = b` between `-1` and `1`. The reply has the same fields, each `null` where
unproved:

* `isEmpty` as of `polytope.programs`, from the program of the cost zero;
* `factorRanges`, from the unit costs (`LinProg.certify_sound`);
* per direction `range`, the two ends of `dᵀ(c + G x)`, from `LinProg.certifyAffine` at `d` and `-d`;
* per direction `support`: `value` an upper bound of `dᵀ(c + G x)`, and `x` exactly feasible
  factors. The point `c + G x` is not sent, being a rounded product.

`certifyAffine` (`LinProg.certifyAffine_sound`) hands the solver `Gᵀd` summed in the scalar and
takes `Gᵀd` and `dᵀc` exactly in the check, so a bound is rounded once, outward. `range` and
`support` are `null` for factors proved not to exist. Fixtures 12600-12603 (`oracle-unsound`): a
constrained set, one whose offset and cost round, an empty one, and one without constraints.

A checked answer needs finite data: a NaN (`null`) or an infinity (`"inf"`, `"-inf"`) is read as
another number. An inequality row with the offset `"inf"` bounds nothing and is left out; any other
value that is not finite, in a cost, a coefficient or an offset of a row that is read, or in a point,
claims nothing (`null`, `false`, every point extreme; `keepRows`: also an offset `"inf"`). The bounds
`lb`, `ub` of a variable keep their meaning. Fixtures 17950-.

With `c` (and `G`, row-major, `n` columns, a row per entry of `c`) `global.linprog` bounds the
affine functions `dᵀ(c + Gx)`: each of `costs` is a direction `d`, the solver gets `Gᵀd` summed in
the scalar and the check takes `Gᵀd` and `dᵀc` exactly (`LinProg.certifyAffine_sound`). They need
`certify` (or a guaranteed dtype). With `n = 0` the reply is the lower bound `dᵀc` rounded down
only, as CORA.cpp's certificate (fixtures 18300-).

`global.linprog` takes `n`, `Aineq`, `bineq`, `Aeq`, `beq`, `lb`, `ub` (scalars, the matrices
row-major with `n` columns) and `costs`. The reply is `raised` (CORA.cpp's error or `null`) and
the results. Per cost they are `status`, `x`, `fval`, `dualIneq`, `dualEq` at `nearest`, and at a
guaranteed dtype `lower` (at most the cost of every feasible point), `x` (a feasible point),
`upper` (at least its cost) and `empty` (no feasible point).

| op | fields | reply |
| --- | --- | --- |
| `global.exactTime` | `a`, `b` (lists of doubles, `b` optional), `k` | `sum`, `diff`, `times` as `N*2^-1074`, `lt`, `le`, `nearest`, `diffNearest`, `ratUp`, `diffRatUp` (`ExactTime`: ℚ arithmetic; `nearest` by `nearestDyadic`, within `2^-53` of the time or `2^-1075` (`abs_nearestDyadic_sub_le`); `ratUp` of the time left, at least it (`le_ratUp`), refused at a guaranteed dtype below 0) |
| `global.timeSetdiff` | `U` (pairs of doubles), `t0`, `t1` | `U`, the parts outside of `(t0, t1)`, exactly, as `N*2^-1074` (`LinearSys.verifyTimeSetdiff`; a time that leaves is in `[t0, t1]`, `mem_Icc_of_not_mem_verifyTimeSetdiff`) |
| `polytope.programs` | `P` (`n`, `A`, `b`, `Ae`, `be`: rows as lists), `directions` | per direction the `upper` and `lower` support (`status`, `value`, `x`), `isEmpty`, `isBounded` (`null` in 1D), `boxBounds`, `chebyshev` (`priv_linear_programs.cpp`). Guaranteed dtypes: a support is `upper` (at least the largest value) and `lower` (at most the least), `boxBounds` the same per coordinate, `isEmpty` `true` by Farkas or `false` by a point, `isBounded` `true` where every coordinate has both bounds, `chebyshev` `null`; `null` where unproved |
| `polytope.hullPrograms` | `points`, `queries` | `inHull` per query, the `extreme` indices |
| `conZonotope.factorPrograms` | `Z` (`n`, `m`, `c`, `G`, `A`, `b`), `directions` | `isEmpty`, `factorRanges`, per direction `range` and `support` (`priv_linear_programs.cpp` of ConZonotope; fixtures 11540-11541) |
| `conZonotope.cut` | `Z` (as `factorPrograms`), `P` (`A`, `b`, `Ae`, `be`) | `C`, `d`: the rows of the polytope on the factors (`ConZonotope::cut`; fixtures 11560-11561); a factor in the unit box whose point lies in `P` meets `C ξ ≤ d` (`Float.cutFloat_outer`: `d` carries the rounding of `C`, zero at `nearest`) |
| `sparseMatrix.ops` | `rows`, `cols`, `i`, `j`, `v`, `x`, `u` | `matrix`, `dense`, `transpose`, `matvec`, `matvecDown`, and for a square matrix `augmented` and `quadBoundUp` (`SparseMatrix`; fixtures 11550-11552). Proved in `SparseMatrixFloat.lean`: stored entries are the coordinate sums rounded up and exact without repeats (`sparseMatrixFloat_entry`), the products bound the stored matrix's from above, `dense`, `transpose` and `augmented` are exact, `xᵀ M x ≤ quadBoundUp · ‖x‖²` |
| `polytope.boxPrograms` | `P`, `lb`, `ub`, `costs` | `empty`, per cost `ranges` and `maxima`, `bounds`, `chebyshev` (`Polytope::linear_programs`). Guaranteed dtypes: `ranges` and `bounds` outer bounds, a maximum an upper bound `value` and a feasible point `x`, `empty` as `isEmpty`, `chebyshev` `null`; `null` where unproved |
| `polytope.compactRows` | `P`, `f` (`normalizeOffsets`, `normalizeRows`, `equalityToInequality`, `compactZeros`, `compactToEquality`), `tol` | the rows `A`, `b` (and `Ae`, `be` but for `equalityToInequality`), for `compactZeros` `empty` (`priv_compact.cpp`, `HalfspaceCompact.lean`; fixtures 11702-11705, 13000-13002). `equalityToInequality` and `compactToEquality` (exactly opposite rows only) keep the set (`…_exact`), `compactZeros` keeps every point and answers `empty` only for a row that is exactly zero (`…_outer`); the two normalizations round and have no theorem |
| `polytope.selectRows` | `P`, `rows`, `eqRows` (positions from 0, any order, repeats allowed) | `P`, the rows at these positions with their slacks (`HPolytope.selectRows`, `Polytope::select_rows`; every dtype; fixtures 14750-14753). Every choice keeps every point (`selectRows_outer`) |
| `polytope.stackRows` | `P`, `P2` (no error boxes) | `P`, the rows of `P`, then those of `P2`, equalities likewise (`HPolytope.stackRows`, `mem_stackRows_nominal_iff`) |
| `polytope.rescaleCols` | `P` (no error box), `c`, `r` | `P`, the rows read at `c + diag(r) d` for `d` in the unit box, the roundings in the slacks `b_error`, `be_error` (`HPolytope.rescaleCols`, `mem_rescaleCols_nominal`) |
| `polytope.selectCols` | `P` (no error box), `cols` (positions from 0) | `P`, its rows at these coordinates (`HPolytope.selectCols`, `mem_selectCols_nominal_iff`); every dtype; fixture 15614 |
| `polytope.containsPoint` | `P`, `point` (`n`) | `contains`: every row decided exactly in ℚ (`HPolytope.containsPoint`, `containsPoint_sound`), at every dtype and without a tolerance. `true` proves the point in `P`, `false` proves it outside, `null` only for a polytope with an error box; fixtures 14905-14908, 14925-14927 |
| `polytope.keepRows` | `P`, `keep` (positions of inequality rows from 0; any proposal) | `proved`: whether every inequality row left out follows from the kept ones and the equalities, decided by a certified bound without a tolerance (`LinProg.keepRowsCertified`, `keepRowsCertified_exact`; for the drops of `priv_compact.cpp`). `true` means the same set. Every dtype; fixtures 15140-15143, at `nearest` 15150-15153 |
| `polytope.hullWeights` | `points`, `x`, `support` (positions from 0) | `inHull`: whether weights solved exactly on the points of the support are a convex combination that is `x` (`LinProg.hullWeights`, `hullWeights_sound`, CORA.cpp's `aux_weights_proved`). No solver, every dtype; fixtures 14909-14911, 14929-14931 |

## `neuralNetwork.verifyZonotack`, `neuralNetwork.verifyHeuristic`

CORA.cpp's verify at the bounding `"conzonotope"` (`verify.cpp`, `priv_verify_zonotack.cpp`):
`Float.SetBasedNet.verify` on a chain of `layers` (`relu` or `identity`) with the enclosure
`Float.ReluLayer.enclosures`, the boxes `lo`, `hi` and the polytopes `A`, `b`, `K`, `cases`,
the options under CORA.cpp's names.

A box need not be binary32. The bounds are taken on the box that also holds its ends rounded to
binary32 (`SetBasedNet.outerBox`, in the reply as `outer` where it is wider). Counterexamples are
searched among the binary32 numbers of the box (`SetBasedNet.innerBox`). `sat` reports a point of the
box itself: a candidate is moved into the box of its case and evaluated there (`SetBasedNet.confirm`,
`confirm_sound`; fixtures 15900 to 15905 and 15911). The other verify ops do the same.

Reply: `status` (`sat` with `x`, `y`; `unsat`; `unknown`), `batches`
and the counts. At round-to-nearest the run is CORA.cpp's, bit for bit. At a guaranteed dtype `unsat`
is `SetBasedNet.verify_encloseChain_verified`: no input of a case's box has its real output in a
polytope of that case (fixture 10512); `sat` is `verify_falsified`'s, about the float `Φ` only
(10510); served there for `verified_margin >= 0` only (`step_requireProvedVerify`, 10513).
`verifyHeuristic` is `Float.SetBasedNet.computeHeuristic`, its `candidate`
`computeHeuristic_candidate`'s at every dtype (10511). `scripts/check-axioms.lean` (question 11)
requires both theorems and the gate; `check_sound.py` checks `unsat` at the box's corners and center.

A layer's `activation` may also be `sigmoid` or `tanh`, with `k`, the depth of the exponential's reduction
(ignored at `nearest`). Such a chain is served by `Float.SetBasedNet.verify` with `ActNet.enclosures`: the lines
of CORA.cpp's `poly_method` `bounds`, every input with a generator, every neuron's error with one, splits of the
input only. It is served without limits of generators, ReLU rows and the other options that name neurons. With
`backward_bound` the rows also get CROWN's backward bound (`ActNet.crownBounding`): a ReLU's chord above and lower
slope below as CORA.cpp's, a sigmoid's or tanh's two parallels around the forward line. With the bounding
`"zonotope-alpha"` and `alpha_method` `"crown"` (the VNN-COMP preset's) the boxes still open then get the best
bound over `alpha_iterations` of Adam on the ReLUs' slopes (`alpha_step_size`, `beta1_pow`, `beta2_pow`,
`adam_floor`); the other activations have no slope. `"zonotope"` as `alpha_method` is refused. `unsat` is
`SetBasedNet.verify_actNet_verified`, with `backward_bound` or `"zonotope-alpha"`
`SetBasedNet.verify_actNet_crown_verified`. The
candidates of `sat` are confirmed with the sigmoid as CORA.cpp computes it, `1 / (exp(-x) + 1)`, and `tanhUp`, at
`nearest` the machine's `tanh` as in CORA.cpp. At a guaranteed dtype the point is evaluated in floats with 26
halvings, so `sat` there is a candidate, not a proof. At a guaranteed dtype the secant's line is much looser than at `nearest` (its error is
about its slope at `[-1, 1]`), so fewer chains verify there. Fixtures 16120-16125, 16170-16175.

CORA.cpp's VNN-COMP bounding: `bounding_method` `"zonotope-alpha"` (default `"conzonotope"`) and
`backward_bound` take `Float.SetBasedNet.crownBounding`, CROWN's bound and the ascent of the ReLU
slopes, with `alpha_method` (`"crown"`, `"zonotope"`), `alpha_iterations`, `alpha_patience` and,
where there are steps, `alpha_step_size`, `adam_floor` and the powers `beta1_pow`, `beta2_pow`
(`0.9^t`, `0.999^t` from `t = 1`). `unsat` is then `SetBasedNet.verify_crownBounding_verified`, at any
slopes (12450-12452 at nearest, 12453-12458 at sound dtypes).

With `trace` (default `false`; the reply grows with the steps) every set of `batches` adds `alpha_lower`, the
columns of the rows' bounds that the steps on the slopes took, `K` entries per polytope; `lower` is the bound
before them. With `"crown"` it is one column, the best over the ascent, none where the box was closed before;
a polytope that the box had excluded keeps its bound (CORA.cpp bounds it too where another box of the batch
leaves it open; only the open ones' numbers agree). With `"zonotope"` it is a column per step in which the box
was open, all rows of the zonotope at that step's slopes. Fixtures 16108-16111 and 16158-16161.

Fewer generators: `num_init_gens` (the input dimensions with one), `num_approx_err` (the error slots
per ReLU layer) and `approx_error_order` (`"sensitivity*length"`, default `"length"`), CORA.cpp's
choices bit for bit with the `input_split_heuristic` `"zono-norm-gradient"` for limited inputs; not
with the `alpha_method` `"zonotope"`. The theorems hold at any choice (12468, 12469, 12472-12476, 12486, 12487).

Convolutions, batch normalizations and average poolings are matrices: a chain of them is served as dense
layers. CORA.cpp's run on the native layer is this one bit for bit if the transposed map also sums its products in the
order of the outputs (channel, row, column), as the dense matrix does. A max pooling is a graph of ReLU and identity
layers, `b + relu(a - b)` over the pairs of a window (13325, 13331).

The VNN-COMP presets' order of Fourier-Motzkin: `fourier_motzkin_order` `"cora"` (default `"coralean"`), a row's
sum less its term (`Interval.contractHalfspaceRowSum`), CORA.cpp's bit for bit (13200-13203,
`conZonotope.fourierMotzkinBounds` with `order`; 13204, 13208).

The presets' splits, `exact_backprop`, any heuristic or look-ahead: `split_choices`, per batch of the branch
and bound and per open set (their positions among the open sets) a list of splits, an input factor
`[g]` (its column in the output set) or a neuron `[l, i]` (neuron `i` before ReLU `l`, both from 0, in two pieces
at zero, `num_splits` 2). Without it the splits are the `input_split_heuristic`'s with the slopes held. The
order of the list is the order of the pieces, the last split fastest: CORA.cpp's neurons, then its input
factors. A set without a list is not split. The theorems hold at any list (13204-13211).

Remembered splits: with `remember_point_splits_only` the children remember the side of zero of a split neuron:
`true` of one whose input has no error (CORA.cpp's name), `false` of each; without it none. Later passes hold
the neuron on its side (`ReluLayer.hold`): at least zero, the ReLU's line is `x`, without error or error slot;
at most zero, it is `0`. The split's rows are raised by the input's error `e`: `G b <= (0 - c) + e` and
`-G b <= c + e`. The theorems hold at any choice (13312-13315 at nearest, 13316-13319 at a sound dtype).

A box without an input on the sides it remembers is closed (`SetBasedNet.closeEmpty`), in CORA.cpp's order: after
CROWN's backward bound and before the steps on the slopes. So it takes no step, and what it would still exclude does
not prolong the ascent of the batch's other boxes under `alpha_patience` (15912, 15914, at nearest 15962, 15964).

Skip connections: a layer may name the earlier output it reads (`source`, `-1` the input, `j` layer `j`) and
`residuals`, a list of a `source` and a map `R` (the identity without one), as `neuralNetwork.evaluateGraph`.
The run is on the list of layers `ReluGraph.layers`, which carries on the outputs still read, and neurons are
numbered as in the request. `unsat` is a statement on the acyclic network with additions
(`verify_encloseChain_graph_verified`, `verify_crownBounding_graph_verified`, and for `verifyCrownBab`
`verifyCrownBab_graph_verified`, for `verifyReluBab` `verifyReluBab_graph_verified`). The order of operations is CORA.cpp's, but for one thing: the bias is added
before the residuals at points too, as CORA.cpp's zonotopes do, `((W x + b) + R1 x1) + R2 x2`
(13300-13305 at nearest, 13306-13311 at a sound dtype).

CORA's ReLU rows (`num_relu_constraints`, `relu_constraints_all`): a run that refines with them needs
`relu_row_choices`, per batch and open set the neurons `[l, i]` with the rows `ReLU(x) >= 0` and
`ReLU(x) >= x` (`relu_constraint_faces` `"cora"`), in any order (`ReluLayer.reluRows`; 13206, 13207, 13210, 13211).

## `neuralNetwork.verifyCrownBab`

CORA.cpp's verify at `refinement_method` `"crown-bab"`:
`Float.SetBasedNet.verifyCrownBab` on a chain and a property as
`verifyZonotack`'s. The options have CORA.cpp's names (`crown_bab_steps`, `crown_bab_root_steps`,
`crown_bab_alpha_step`, `crown_bab_beta_step`, `crown_bab_batch`, `crown_bab_witnesses`,
`relu_bab_init_gens`, `relu_bab_crown_rounds` (0 or 1), `relu_bab_crown_iterations`, `relu_bab_crown_step`,
`verified_margin`, `max_candidates`); `beta1_pow`, `beta2_pow`, `adam_floor` as there; `frontier` and
`batches` bound the open nodes and the batches (CORA.cpp's memory and time). Reply: `status` (`sat`
with `x`, `y`), `open_polytopes`, `nodes`, `verified_nodes` and, if there was a search, `root_margin`
(CORA.cpp's `crown_bab_*` statistics). At round-to-nearest the run is CORA.cpp's, bit for bit; the
closing attack is not part of it. At a guaranteed dtype `unsat` is
`SetBasedNet.verifyCrownBab_verified` (12459-12461 at nearest, 12462-12467 at sound dtypes).

CROWN's windows (`relu_bab_crown_windows`, default `false`): every neuron that CROWN bounds is bounded on its
receptive field alone (`CrownNet.reads`, `CrownNet.windowBounds`), which the matrices' zero pattern gives. The
entries left out are exact zeros and the others keep their order, ascending inputs and outputs (channel, row,
column), in sums that nest to the right, so the bounds are those of the whole pass and of CORA.cpp's windows on
its reference backend. `unsat` is `SetBasedNet.verifyCrownBab_verified` with and without them (16180-16183).

`K` may be a list, the number of rows of each polytope in the order of `cases`; `A` and `b` hold the rows one
after the other. CORA.cpp pads the shorter polytopes with rows whose `b` is infinite and leaves these out, here
they are not sent. A polytope of a mix is searched by its own number of rows (15915, 15916).

With `affine_bab` polytopes of one row are first searched on the affine forms, CORA.cpp's
`affine_bab_steps` 0: `affine_bab_slopes` (`"crown"` or `"chord"`), `affine_bab_polyak`,
`affine_bab_batch`, `frontier_bytes`, and its constants `affine_target` (`verified_margin` plus
1e-4), `machine_eps`, `empty_side` and `tiny`. The reply adds `affine_verified` and `affine_nodes`
(12477-12485).

CORA.cpp's steps in float32 (`crown_bab_search`, `affine_bab_search`) only choose the slopes and multipliers at
which one pass in float64 bounds a node. `guides` hands these numbers in, a list of objects with a
`case`, a `polytope` and `nodes`; the bounds are computed here, and `unsat` holds at any numbers:

* without `polytope` the root of all open rows (more than one open polytope), one node;
* with it the search of that polytope: node 0 the root, node `m + 1` the `m`-th child bounded. A node is
  a list of an object per row, `alpha` (the slopes, clamped to `[0, 1]`) and `beta` (the multipliers, clamped
  to `[0, inf)`), each a list per ReLU layer of a column per neuron (a column of no rows: CROWN's);
* with `affine` true the search on the affine forms: node `m` the `m`-th bounded, an object of `evaluated`
  (whether float32 closed it and it is bounded here; else it stays open), `p` and `q`, columns per split;
* `next` on a search (`crown_bab_fsb`): node by node as `nodes`, the neuron `[l, i]` that an open node splits next,
  `[]` for none left (closed nodes: anything).

Fixtures 13212-13214 at nearest are CORA.cpp's runs, 13215 splits neurons in an arbitrary order; 13216-13219
are the same at a sound dtype.

With `trace` (default `false`; the reply grows with the nodes) the reply adds `boxes`, the bounds that the run
takes, the values the verdict is decided on, in the order of the run; boxes and searches that the run does not
reach are absent. Per box:

* `case`;
* `record_bounds` and `layer_bounds`, per ReLU layer `l` and `u`, the bounds of its neurons' inputs (without the
  entries that a graph's layer carries on): of the zonotope's record, and those at which the run goes on, after
  CROWN's bounds cut them. They are equal at `relu_bab_crown_rounds` 0;
* `enclosed_bounds`, likewise: the bounds that the zonotope's second pass takes its lines at, its own intervals
  cut by `layer_bounds`;
* `roots`, where more than one polytope is open: `polytopes`, the weakest first, and `bounds`, the column of
  their rows' bounds at the root, an entry per row of each;
* `searches`, per polytope that stays open: `polytope` and
  * `affine`, if the search on the affine forms ran: `root`, the row's bound on the whole box, and `nodes`. A
    node has `empty` (a side has no factor) and `values`. By Polyak's steps that is one bound. With `guides` it
    is two, at the guide's multipliers and at none, and the node is closed if one exceeds the margin. A node
    that is not evaluated has none;
  * `crown`, if the search with CROWN's bound ran: `root`, the column of the rows' bounds, and `nodes`, a
    row per node bounded below the root and a column per row of the polytope: the best bound of the node and
    the nodes above it. The order: per batch the children on the inactive side, then on the active one.

CORA.cpp's `affine_bab` value of a node is the larger of `values`, `+inf` where `empty`, `-inf` where `values` is
empty. CORA.cpp bounds the roots' rows in chunks where its memory budget demands; this run takes them at once.

## `neuralNetwork.verifyReluBab`

CORA.cpp's verify at `refinement_method` `"relu-bab"`, the preset relusplitter:
`Float.SetBasedNet.verifyReluBab` on a chain or a graph and a property as `verifyZonotack`'s; `K` may be a list,
as at `verifyCrownBab` (15919). The options have
CORA.cpp's names (`relu_bab_init_gens`, `relu_bab_crown_rounds` (0 or 1), `relu_bab_crown_iterations`,
`relu_bab_crown_step`, `relu_bab_crown_windows` (as in `verifyCrownBab`), `relu_bab_faces`, `backward_bound`,
`verified_margin`); `beta1_pow`, `beta2_pow`, `adam_floor` as there. Reply: `status` (`unsat` or `unknown`),
`open_polytopes`, `nodes` and `verified_nodes` (with the searches' roots, which CORA.cpp's statistics leave
out), and `bounds`, the best row's bound of every node: a node before its children, the child at most
zero first. With `trace` (default `false`) `boxes` adds per box run `case`, `record_bounds`, `layer_bounds`
and `enclosed_bounds`, as at `verifyCrownBab`, and `searches`: `polytope` and `nodes` per search, in the order run. `bounds` is the
searches' bounds one after the other, `nodes` entries each.

The steps on the multipliers and the order of the splits only choose where the bound is taken. `guides` hands
them in, a list of an object per search:

* `case` and `polytope`;
* `order`, the crossing neurons `[l, i]` in the order of the splits, and `slopes`, the slope of each one's chord
  (a column; CORA.cpp's `sigma`);
* `nodes`, an object per node bounded: `path`, a side per split (`true`: at least zero), and `rows`, per row of
  the polytope a column of three multipliers per neuron of the node, split or with faces: CORA.cpp's `nu` over
  the norm in float64, the neuron's three blocks one after the other.

A node that `guides` leaves out stays open. At round-to-nearest the bounds are CORA.cpp's `priv_dual_certificate`'s,
bit for bit; at a guaranteed dtype `unsat` is `SetBasedNet.verifyReluBab_verified` (on a graph
`..._graph_verified`), at any order, slopes and multipliers. The points that CORA.cpp checks on the way
(`relu_bab_witnesses`), Farkas' certificate (`relu_bab_farkas_steps`) and the root's slope steps
(`relu_bab_alpha_iterations`) are not part of it; the preset leaves the last two at 0 (13320-13323 at
nearest, 13326-13329 at a sound dtype).

## `neuralNetwork.verifyPgd`

CORA.cpp's attacks `"pgd"`, `"fgsm"` (by its options) and `"center"` of verify
(`priv_verify_attacks.cpp`; CORA.cpp#602): `Float.SetBasedNet.verifyPgd`, in CORA.cpp's order, on a chain
of `layers` (`relu` or `identity`, as `verifyZonotack`), the boxes `lo`, `hi` and the polytopes `A`,
`b`, `K`, `cases`. `method` is `pgd` or `center`; the options under CORA.cpp's names without `pgd_`
(`steps`, `restarts`, `targeted`, `sizes`, `decay`, `decay_at`, `step_decay`, `momentum`, `hops`,
`hop_steps`, `hop_keep`, `hop_jumps`, `polish_steps`, `polish_step`, `polish_keep`, `polish_every`,
`max_candidates`), lists as column vectors. CORA.cpp's deterministic mode supplies the rest: `rounds` (the
deadline at infinity), `attack_batch` (`NnProblem::attack_batch`), `draws` (the uniform draws in the order
the attack takes them, a matrix each, a row per sample), `adam_floor`, `polish_gate` and the C library's
`beta1_pow`, `beta2_pow` (`pow(0.9, s + 1)`, `pow(0.999, s + 1)`). Reply: `found`, `x`, `y` (if found),
`iterations`, `evaluations`, `candidates`, `drawn`, and `descents`: per descent `x`, `best_x` (a row per
sample), `best_loss` and `best_set` (false: CORA.cpp's infinity, the loss then 0). `nearest` only.

## `neurNetContrSys.verify`

CORA.cpp's verdict of `NeurNetContrSys::verify` (`verify.cpp`; CORA.cpp#602) on one thread:
`NeurNetContrSys.verifyFloat`. The box `lo`, `hi` of the initial set (`n` entries), `rule`
(`sensitivity` or `widest`) and `depth` of the split. The verdicts of the parts are given: `violates`
(per step, specification and simulated run whether its point violates it) and `verdicts` (whether each
reach verified, in the order they run: from a violating run's start if there is one, the whole set,
the pieces). `sens` is the network's sensitivity (outputs by states) at the center of the box and
then of each piece. Reply: `violation` (`[sample, step]` or `[]`), `falsified`, `verified` (neither:
unknown), `reached`, `verified_pieces`, `max_splits`, `boxes` and `leaves` (`{lo, hi}` each) and
`cuts`. `nearest` only.

## `neurNetContrSys.verifyReach` and `neurNetContrSys.verifyReachPoly`

`neurNetContrSys.checkReach` (`n`, `specs` as below, `timeSteps`, `X0`, `sets`, per step
`{timeInterval, timePoint}` zonotopes) checks the specifications on the sets of any run from time `0`
(`NeurNetContrSys.checkReachFloat`, `checkReachFloat_sound`): reply `value`. Windows are read
exactly, without CORA's tolerance; `false` where no step meets a window (fixtures 18136-18153).

The proven `verified` of `NeurNetContrSys::verify`: every verdict is computed here, at every dtype.
`verifyReach`: the fields of `reach` without `sets`; `verifyReachPoly`: those of `reachPoly`. Both
take `specs` (an array of `{set: {A, b}, kind, window?: {lo, hi}}`, `kind` of `specification.check`),
`depth` and `cuts` (the dimension of every cut, depth first, the lower half first; any choice is
sound, a missing entry is dimension 0). `NeurNetContrSys.verifyTreesFloat` and
`verifyPolyTreesFloat` (`verifyTreesFloat_sound`, `verifyPolyTreesFloat_sound`): the initial set
is reached and checked; else its box is split, each half reached and checked, up to `depth - 1`
cuts in a row, stopping at the first failing piece. A step is checked against a specification if
their windows meet (exact rationals, no tolerance): on the set over the step, at an instant that is
the step's start or end on the set at that time. A specification no step meets, a run without a step
and a reach that fails give `verified: false`. Reply: `verified` (else unknown; nothing is claimed
violated), `reached` (sets reached, the initial one among them), `leaves` (the boxes of the pieces
that verified). The verdict holds on all of `[0, tFinal]`, for the grids of `timeSteps` and `lastSteps`
too. Fixtures 15100, 15101, at `nearest` 15110-15112 (in 15112 the rest is `2^-54`: `0.9` is above `3 * 0.3`).

## `neurNetContrSys.falsifyReach`

The certificate of a falsified closed loop: the reach from one start state shows a violation, and a
run with it exists. The fields of `verifyReach` without `X0`, `U`, `depth` and `cuts`; instead the
initial box `lo`, `hi`, the start state `x0` (refused if outside of the box, compared exactly) and
the held external input `u`. With `u_lo`, `u_hi` (optional, sent together) the input used, the
zero without `u`, is refused outside of these bounds too; the run then starts in the initial box
under an input of the input set (`falsifyTreesFloat_sound_box`). The grid may be given by `periods` in place of `tFinal`.
`NeurNetContrSys.falsifyTreesFloat` (`falsifyTreesFloat_sound`, at the guaranteed dtypes) reaches
from `x0` and stops at the first step end `t`, within the window of a specification, whose set lies
wholly outside of the safe set or wholly inside of the unsafe one. Every step also passes a
regularity check of the plant on a box around its set, by which the run exists. Reply: `falsified`,
and `time`, the exact `t` as a fraction. `falsified: false` claims nothing. Fixtures 18650-18664, at
`nearest` 18670-18684.

## `levelSet.intersect`

CORA.cpp's `LevelSet::intersect` (`intersect.cpp`, CORA's `and_` with a polynomial zonotope;
CORA.cpp#602): `Float.LevelSet.intersectFloat`, the values of the level set's function given. `n`,
`point` (the set has no extent), `c0` and `gens` (its center and dependent generators, a row each),
`g` (`f` at its point), `tol`; `lo`, `hi` (the box contracted to the level set, left out if empty),
`f`, `grad`, `hess` at the box's center, `third_lo` and `third_hi` (the third derivatives over the
box, row `k n + a`, column `b`). Reply: `empty`, `box` (with `lo`, `hi`), else `c`, `G`, `GI` (a row
per generator) and `E` (an exponent vector per dependent generator). `nearest` only.

## `levelSet.intersectSound` and `levelSet.tightenDomain`

The proven forms of `LevelSet::intersect` and `LevelSet::tighten_domain`, served at every dtype,
the level set given as trees (those of `nonlinearSys.reach`, without inputs). `tightenDomain`:
`Float.LevelSet.tightenDomainFloat` (`tightenDomainFloat_outer`): `n`, `constraints`, `lo`, `hi`;
reply `empty`, else `lo`, `hi`. `intersectSound`: `Float.LevelSet.intersectSoundFloat`
(`intersectSoundFloat_outer`): `n`, the tree `f`, the polynomial zonotope `S`, `tol`; reply
`empty`, `box` (with `lo`, `hi`), else `Z`. Both take `p`, `k` (elementary functions and `pi`,
default 20 and 8) and `steps` (bisection of the roots, default 60). Fixtures 13506-13512, at
`nearest` 13513-13515.

## `polyZonotope.stack`, `polyZonotope.subs` and `conZonotope.minkDiffV`

At every dtype. `polyZonotope.stack` (`P`, `Q`): one set above the other, the factors of equal
identifiers shared, `PolyZonotope.stack` (`stack_outer`) and CORA's constructor. `polyZonotope.subs`
(`P`, `Q`, `idu`): the factors `idu` of `P` replaced by the coordinates of `Q`, `PolyZonotope.subs`
(`subs_outer`), then the replaced factors removed (`rmUnused_outer`), the constructor and the
constants folded into the center. `Q` must have neither independent generators nor an error box.
Both reply `P`, at `nearest` bit for bit that of CORA.cpp when the operands are sent as its
constructor stores them, equal exponents merged (45 random calls each).

`conZonotope.minkDiffV` (`Z`, `V`, one vertex per column): the zonotope minus the hull of the
vertices, `ConZonotope.minkDiffV` (`minkDiffV_outer`), the translated zonotopes intersected in turn;
reply `cZ`. Fixtures 15851-15870 are these, the methods of `taylm.interval`, `taylm.reexpand` and
`atomicProposition`.

## `syntaxTree.contract`

`SyntaxTree.contractFloat` (`contractFloat_sound`), at every dtype: the forward-backward contraction
of CORA's `syntaxTree.m` for one expression, with every operator of that class. Fields: `tree`, the
box `B` (`inf`, `sup`), the interval `target` (dimension 1), and optionally `p`, `k` (elementary
functions and `pi`, default 20 and 8) and `steps` (bisection of the roots, default 60).

A tree is `{"x": i}` or `{"op": name, "args": [...]}`. The operators of two trees are `add`, `sub`
and `mul`, one operand of which may be a number `{"const": c}`. Those of one tree are `power` and
`mpower` (with a natural `k`), `exp`, `log`, `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`,
`sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `neg`, `uplus`. `sum` and `prod` fold any number
of trees from the left; `mtimes` takes a row and a column of trees and is one entry of the product.

Reply: `value`, the range of the expression over the box, and `status`. `ok` comes with `box`, which
holds every point of `B` whose value lies in the target; `emptySet` and `outOfDomain` say that there
is none. A node that is not certified refuses the request: an operand outside the domain, below 1
for `log`, off the principal branch for `tan`, or a value above `2^p / 2` for the functions with a
series. Fixtures 15822-15843, at `nearest` 50 more.

## `levelSet.decideBox`

The proven forms of `LevelSet::fun_han` at an interval, `LevelSet::contains` and
`LevelSet::is_intersecting`, at every dtype: `LevelSet.funHanFloat` (`funHanFloat_mem`),
`LevelSet.containsBoxFloat` (`containsBoxFloat_sound`) and `LevelSet.isIntersectingBoxFloat`
(`isIntersectingBoxFloat_outer`). Fields: `n`, `constraints`, a list of `{"f": tree, "op": "le" | "lt"
| "eq"}`, the box `lo`, `hi` (equal ends for a point), `tol` and `p` (default 20).

Reply: `values`, per constraint its range `lo`, `hi`, or `null` where the tree is not certified
within its domain; `contains`, `true` only if the whole box lies in the level set, without a
tolerance; `isIntersecting`, `false` only if no point of the box does. `tol` serves the last one and
must not be negative. Fixtures 15120-15124, at `nearest` 15130-15134.

## `levelSet.complement`, `levelSet.splitEquality` and `levelSet.lift`

CORA.cpp's operations of the same names on constraints given as expressions, exact at every dtype
(`ExprLevelSet.complement_exact`, `.splitEquality_exact`, `.lift_exact`). Fields: `program` (the steps
of `global.expr`), `f` (the step of each constraint) and `ops` (`le`, `lt` or `eq` for each). `lift`
also takes `N` and `dims`, the coordinate of each variable, from 0. A set is replied as `trees` and `ops`, `null`
without constraints: `L`, or `eq` and `ineq`. `complement` refuses all but one inequality. A quotient
by zero and functions outside their domain count with Lean's values. Fixtures 15906-15908,
at `nearest` 15956-15958.

## `nonlinDASys.linError`

CORA.cpp's linearization error of a DAE step (`priv_dae_lin_error.cpp`, CORA's
`priv_linError_mixed_noInt` and its `_comp`; CORA.cpp#602): `NonlinDASys.linErrorFloat`, in
CORA.cpp's order, with CORA.cpp's sign (`f`'s error less `C F⁻¹` times `g`'s). The request
holds the linearization: `xStar`, `yStar`, `uStar`, `gStar` (columns), `D`, `E`, `Finv` and
`CFinv`. It holds the sets `R`, `Vy` and `U0` (`U0` left out without inputs). The `decomposition`
has `vGen` and `subsystems` of `{X, Y, Uv, Uy, Uu}`, and is left out for the whole system. Then come
`errorOrder`, `zonotopeOrder` and `hessians`: per call of `hessian_enclosure` in
order its box (`x`, `y`, `u` of `{lo, hi}`, not read) and `f`, `g`: an entry `(i d + j) d + k` of
row `i` is `null` (zero) or `[lo, hi]`. Reply: `set`, `bound`, `boundX`, `boundY`, `algebraic`, and
`boxes`, the boxes the oracle asks the derivatives for (to compare with the recorded ones).
`nearest` only.

## `nonlinDASys.checkDecomposition`

CORA.cpp's check that a decomposition leaves no state and no constraint without a remainder,
`NonlinDASys.DecompositionIn.ownsAll` (`ownsAll_owns`), at every dtype. The request holds `n`,
`p`, `m` and `decomposition` as `nonlinDASys.linError`, whose shapes are checked by reading it.
Reply `accepted`: there is a subsystem, every state has a nonzero entry in some `X` and every
algebraic variable in some `Y`, and neither has a `NaN`. Fixtures 18750-18752.

## `nonlinDASys.newtonTest`

Whether a steady state is proved near a candidate, `NonlinDASys.newtonTestTrees`
(`newtonTestTrees_root`), at every dtype. The request holds `n`, `p`, `m`, the trees `f`, `g` and
`tuning` as `nonlinDASys.reach`, the input `u`, the stacked candidate `z = (x, y)` and the radius
`r`. Reply: `value`; `true` proves that exactly one point within `r` of `z`, in the sup norm, has
`f = 0` and `g = 0` at `u`. The optional `inverse` is an approximate inverse of the Jacobian at `z`,
as computed by the caller: any matrix is sound, a poor one fails. Fixtures 15608 and 15609.

## `nonlinDASys.reach`

The proven reach of a differential-algebraic system, `NonlinDASys.reachLoopFloat`, at every dtype
(`dynModelFloat_reachLoopFloat_outer`). The request holds the sizes `n`, `p`, `m` and the trees `f`
and `g` (those of `nonlinearSys.reach`, `{"x": n + j}` being the algebraic variable `y_j`), `tuning`
(of the elementary functions), the zonotopes `X0` and `U`, `timeStep`, `taylorTerms`,
`zonotopeOrder` and `points`, one per step: `xStar`, `yStar`, and the matrices `M` (`C F⁻¹`), `N`
(`F⁻¹`) and `S` (`F⁻¹ D`) as computed by the caller. Any values are sound; poor ones fail.

The start of the algebraic variables is the box `Y0` (`lo`, `hi`), or the `relation` of an earlier
step (`xStar`, `yStar`, `S`, `lo`, `hi`): the sets hold the solutions that start there with `y`
continuous. Optional: `abstrerrX`, `abstrerrY` (the last step's bounds, default 0), `enlarge`
(default 1.1), `floor` (added to the guess of the deviation, default 2^-40) and `fuel` (default
100).

Reply: `steps`, each with `timeInterval`, `timePoint`, `algebraicInterval`, `algebraicPoint`, the
box `lo`, `hi` of the deviation `y - yStar + S (x - xStar)`, `abstrerrX` and `abstrerrY`. An error
where a box leaves the domain or a guess is never confirmed. Fixtures 14960-14963, at `nearest`
14970-14973; 14963 and 14973 start from both branches of a circle and are refused.

## `global.expr`

CORA.cpp's symbolic expressions (`global/expr/`; CORA.cpp#602): `ExprData` with the constructors
and the derivative of `ExprFloat.lean`, the values of `ExprEvalFloat.lean` and the ranges of
`ExprEncloseFloat.lean`. The request's
`program` lists steps, each building an expression from earlier steps. The steps are `const` (`v`),
`var` (`i`), `plus`, `minus`, `times` and `rdivide` (`a`, `b`), `neg` (`a`), `pow` (`a`, the integer
`n`), `rpow` (`a`, the scalar `p`), `fn` (`f`, `a`) and `diff` (`a`, the variable `i`). The reply
holds `trees` (`(c v)`, `(x i)`, `(add a b)`, `(pow a n)`, `(sin a)`, ...) and `raised`, each per
step. Given `points`, it adds `values`, the value per step and point; given `boxes` (`{lo, hi}`),
`ranges`. Given `matrix` (`exprs`, `first`, `rows`, `cols`), it adds `matrices`, as
`Expr::eval_matrix` per point. Given `nonzero`, it adds the ranges of those steps, `null` for a
zero. A real power other than 1/2 and atanh are refused (`unsupported: ...`). `nearest` only.

`global.exprSubstitute` takes a `program` and the steps `f` and `values`, and replaces the variable
`i` of every `f` by `values[i]` (`ExprData.substituteFloat`). The reply holds `trees` and `raised`,
each per expression. The new expression is the composition over the reals
(`ExprData.eval_substituteFloat`), a step `diff` of the program the derivative
(`ExprData.diffFloat_hasDerivAt`): two constants are folded only where the result is exact, else the
node stays (`ExprData.eval_fold_ne`). Every dtype; constants are finite.

Given `system` (`f`: the steps of a system's components, `d`: the number of variables, `third`,
`dae`), the program is followed by the steps of the system's derivatives (`ExprSystemFloat.lean`).
First comes the Jacobian (r d entries, row-major), then the Hessian (r d d), then, with `third`,
the third derivatives (r d d d). Without `dae` they are taken in `NonlinearSys`'s order, with `dae`
in `NonlinDASys`'s. `matrix` may be a list of matrices and `nonzero` a list of index lists; the
reply then lists one answer for each (fixtures 11710-11711).

## `global.linprogScale` and `global.vertexTensor`

`global.linprogScale` scales the rows of the program `n`, `Aineq`, `bineq`, `Aeq`, `beq` (finite scalars) by
powers of two, CORA.cpp's `linprog_scale_rows` with `keep`: the feasible set stays
(`LinProg.scaleRows_feasible`). The reply holds the four arrays, fixture 15883.

`global.vertexTensor` takes `members`, a list of vertex lists, and replies with `rows`, every list filled up to
the longest one with its last vertex. A member without a vertex has rows of `null` (NaN).
The vertices stay (`vertexTensor_exact`), fixture 15884.

## `global.drawIds`

CORA.cpp's `priv_draw_ids` and `priv_reserve_ids`, `PolyZonotope.drawIds`: `requests`, each
`{"draw": n}` or `{"reserve": ids}`, from the counter `top` (optional, `0`; CORA.cpp's counter is
one per process). Reply `ids`, per request the identifiers drawn. No identifier is drawn twice and
none that was reserved before (`PolyZonotope.drawIds_fresh`). Fixtures 18710-18712.

## The values behind a verdict

What a proven function computes on its way to a verdict, for comparisons (fixtures 18730-18734).

* `linearSys.verifyZonotopePass` with `values: true`: every full step also has `support`, per
  specification and row `a` of it the set's `verifyZonoSupportUpFloat`, `a'c + Σ|a'g| + |a|'r`
  rounded up. A safe set's flag compares it with the offset; an unsafe set's flag asks for a Farkas
  certificate in other directions.
* `linearSys.verifyZonotopeRun` with `values: true`: `witnesses`, per witness the boxes `{lo, hi}`
  of its initial point `x0`, its input `u0` and its output `y = C x(t)`, `null` where the
  exponential or the input's solution is not enclosed.
* `location.guardCut` with a polytope `guard` (`A`, `b`, `Ae`, `be`): `R` is a list of bundles
  `{Zs}`, `guardIntersect`, `guardOrder`, `fmPasses`, `box`, `enclose` and `k` as in
  `hybridAutomaton.reachSound`. Reply `members`, per basis of `enclose` the basis `B`, the box
  `lo`, `hi` in it and the member `Z` of `Location.guardCutFloat`, or `empty`: then the cut is.
  `cuts` are the constrained zonotopes in the basis `B` that `box` is taken of (none for
  `zonoGirard`). With `box` `"cert"` the multipliers are those of Lean's simplex: another
  implementation compares its box at its own multipliers by `conZonotope.intervalCert` on a cut.

## `global.scalarInterval`

CORA.cpp's interval of two scalars (`scalar_interval.h`): `a` and `b`, two ends each. Reply `sum`
and `product`, each end rounded outward, a corner with a factor `0` being `0`
(`scalarPlusFloat_mem`, `scalarTimesFloat_mem`; fixtures 18758, 18759), at every dtype.

## `global.trajectory`

CORA.cpp's trajectories (`dynamics/trajectory/`; CORA.cpp#602), `TrajectoryFloat.lean`. `T` is
`{u, x, y, t, timeStep}`: `u` (M, K, m), `x` and `y` (M, S, K, n) as nested lists of scalars, each
optional; `t` the time points, `timeStep` optional. The reply holds `T` as the constructor makes
it (`t`, `timeStep`, `constant`, `M`, `S`, `K`, the arrays) or `raised`. It holds `pointsAt`,
`outputsAt`, `initialState` and `dataPoints` (`x`, `xNext`, `dx`, `u`; `derivatives` asks for
`dx`). Given
`uniform` (a time step or `null`): the trajectory of `uniform_time_step`. Given `parts`: `concat`
of `T` and the parts. Given `points`: `fromPoints`, the states of `from_points`. An operation that
raises answers `{raised}`. `nearest` only (fixtures 11708-11709). `fromPoints` and `pointsAt` move entries only (`trajectoryFromPointsFloat_exact`, `trajectoryPointsAtFloat_exact`); an accepted constructor keeps the arrays and time points given, which are nonnegative and nondecreasing (`trajectoryMakeFloat_sound`).

## CORA's conversions: `capsule.conPolyZono`, `polytope.conZonotopeBox`, `.conPolyZono`, `.polyZonotope`

At every dtype.

`capsule.conPolyZono` (`C`): CORA's segment plus ball, `Capsule.conPolyZono` (`conPolyZono_contains`);
the ball's factor is `r I` itself, no root is taken; reply `cPZ`.

`polytope.conZonotopeBox` (`P` halfspace form, without error box and slack; `B` a box): CORA's
`conZonotope(P, 'exact:supportFunc', B)`, `HPolytope.conZonotopeBox`; reply `cZ` with equality rows
only. It holds `P ∩ B` (`conZonotopeBox_contains`): `B` is the caller's bounding box of `P`, and
nothing checks that it holds `P`. `polytope.conPolyZono` (same fields) is `conPolyZono` of it,
`HPolytope.conPolyZonoBox_contains`; reply `cPZ`.

`polytope.polyZonotope` (`P` vertex form, at most 128 vertices): the vertices joined pair by pair by
`linComb`, `VPolytope.polyZonotopeHull` (`polyZonotopeHull_contains`); reply `P`.

## `conPolyZono.isIntersecting`, `.minkDiff` and `.minkDiffV`

At every dtype.

`conPolyZono.isIntersecting` (`cPZ` and one partner). `P`, a halfspace polytope, or `I`, a box:
`value` `false` proves the sets disjoint (`isDisjointPolytopeConPolyZono`), one row of `P` against the
zonotope of the generators, the constraints dropped; `true` says nothing. The other partners, one of
`Z`, `cZ`, `zB`, `pZ`, `cPZ2`, `C` (capsule), are enclosed in a constrained zonotope and separated
from that of `cPZ` by one direction, `ConZonotope.isDisjointLP` (`isDisjointLP_sound`).

`conPolyZono.minkDiff` (`cPZ`, a zonotope `Z` whose error box holds `0`): `ConPolyZono.minkDiff`, one
`(P + g) ∩ (P - g)` per generator. `conPolyZono.minkDiffV` (`cPZ`, `V`, one vertex per column): the
translates by every vertex intersected, `ConPolyZono.minkDiffV`. Both enclose the difference
(`minkDiff_outer`, `minkDiffV_outer`); for a nonconvex minuend it is not exact. Reply `cPZ`.

## `polytope.levelSet`, `taylm.empty`, `.representsa` and `.supportFunc`

At every dtype.

`polytope.levelSet` (`P` halfspace form, without error box and slack): the rows `A`, `b` of the level
set `A x - b <= 0`, each equality row as two, `HPolytope.levelSet` (`levelSet_exact`); nothing rounds.

`taylm.empty` (`n`): `n` models with a crossed remainder, `Taylm.empty` (`empty_exact`); reply `T`.

`taylm.representsa` (`T`, an array of models; `type` `emptySet` or `point`): `value` `true` proves it
(`representsa_emptySet_sound`, `representsa_point_sound`). `taylm.supportFunc` (`T`, `dir`, `type`
`upper`, the default, or `lower`): `value`, `Taylm.boundDot` (`boundDot_le`): the scaled models are
added merging equal monomials, `Taylm.sumMerged`, so that terms cancel.

## `polyZonotope.contains` and `.innerApprox`

At every dtype. Both propose a preconditioner by `Zonotope.basisInverse`, which the test checks.

`polyZonotope.contains` takes `P` and either `point` (with optional `start`) or a polynomial
zonotope `S` (with optional `fuel`). `value` `true` proves it
(`PolyZonotope.containsPointApprox_sound`, `containsSetApprox_sound`), `false` says nothing. `iter`
is at most 100, default 10. `start`, one value per column of `Exp` and of `GI`, is CORA's `fmincon`
guess of the factors of the point. Without it the search starts at the center of the cube and finds
only points near `c`. An `S` is proven only if its independent generators span the space. `fuel`,
the split rounds, is at most 10, default 4. An `S` that is not contained takes all of them, and the
time grows fast with each.

`polyZonotope.innerApprox` (`P`, `tol`, `iter`, `depth` at most 12, default 6): `Z`, zonotopes each
inside `P` (`PolyZonotope.innerApprox_inner`), possibly none.

## `linParamSys.errorSolution`

At every dtype. `A` (a square matrix zonotope), `V` (a zonotope), `timeStep`, `taylorTerms` from 2 to
1000. Reply `Z`: what an input with values in `V`, from 0 to `timeStep`, adds to the state at the time `timeStep`
(not at earlier times), at any matrix of `A`,
`LinParamSys.inputSolutionZonoFloat` (`inputReach_subset_inputSolutionZonoFloat`). A `taylorTerms`
too small for the step is refused.

## Windows and witness of `linearSys.verifySupportFunc`

`window` (optional) has one entry per row of `Cs`: `null`, the whole horizon, or `{lo, hi}`, `hi`
the horizon when absent. The row is required at the times of this closed window within
`[0, tFinal]`, compared exactly. `verified` means every row holds at all of them
(`verifySupportReducedFloat_sound`), and a falsifying time lies in the window of its row. A window
with no time in `[0, tFinal]` gives neither verdict.

With `values: true` the reply has `kappa` and `mu` of the growth bound `κ e^{tμ}` and, if falsified,
`witness`: `b`, `beta`, the initial point `x0 = c + G b` and the constant input `u = uc + GU beta`,
rounded, and `proven`. `true` means `verifyZonotopeWitnessFloat` shows that the run from the exact
`c + G b` under the exact `uc + GU beta` violates the row at the falsifying time
(`verifyZonotopeWitnessFloat_violated`). `false` claims nothing about these values, the verdict
`falsified` stands: it rests on the support bound, with an input that may vary. Fixtures
18740-18747.

## The `trace` of `linearSys.verifySupportFunc`

`trace` `true` adds `trace`, one object per pass of `LinearSys.verifySupportPassFloat` on the reduced
system, computed only when asked: `timeStep`, `nrSteps`, `outcome` (`notConverged`, `noBound`,
`falsified`, `decided`), and, where the pass ran, the scalars `rD`, `Y`, `f`, `betaF`, `betaW`,
`betaG`, `betaU` and one matrix per quantity, a column per halfspace. `E` and `up` have a row per
time, from `t_0`; `curv`, `inputG`, `cw`, `cwd`, `cov`, `cin`, `low` a row per step; `flag` is an
array of booleans per step. A falsified pass lists the steps up to the falsification.

## Operations of algorithms run generic in the scalar

`partition.intersectingCells`, `markovChain.*`, `linearSys.isequal`, `linearReset.isequal`,
`interval.gridPoints` and `matZonotope.dependentTerms` run one algorithm in the scalar of the
request and are proven at the reals. `<class>.build` of the systems given by functions, of locations,
hybrid automata and parametric and noisy linear systems replies what CORALean constructs of the raw
fields.
Fixtures 29201-29220 of both request files hold one request of each.

## Verdicts that a certificate proves

`true` is proved from what CORA.cpp's solver returns, checked in exact arithmetic; `false` proves nothing. Every
dtype; `tol` positive compares unit rows and needs the machine root of `nearest`. Fixtures 29300-29599, at `nearest`
29600-29899. A polytope is `{"n", "A", "b", "Ae", "be"}`, its rows as lists.

| op | fields | reply |
| --- | --- | --- |
| `polytope.containsRows` | `S`, `P`, `tol` | `value`: `P` lies in `S`, every row of `S` follows from those of `P` (`LinProg.containedCertified`, `containedCertified_within`; `containedCertified_subset` at `tol` 0) |
| `polytope.isequalRows` | `P`, `S`, `tol` | `value`: each lies in the other (`LinProg.equalCertified_within`; `equalCertified_exact` at `tol` 0) |
| `polytope.provedPoints` | `P`, `points`, `tol` | `P`: the points, `null` unless each holds every row up to `tol` (`HalfspaceRows.pointsCertified_within`) |
| `transition.isequal` | `x`, `y` (`{"guard", "reset", "target", "label"}`), `tol` | `value`: `StoredTransition.isequalFloat_within` (`isequalFloat_exact` at `tol` 0); affine resets, halfspace guards |
| `location.isequal` | `x`, `y` (`{"invariant", "flow", "c", "transitions"}`), `tol` | `value`: `StoredLocation.isequalFloat_within` (`isequalFloat_exact` at `tol` 0); linear flows, the transitions in any order |
| `hybridAutomaton.isequal` | `x`, `y` (lists of locations), `tol` | `value`: `StoredLocation.isequalListFloat_within` (`isequalListFloat_exact` at `tol` 0) |
| `parallelHybridAutomaton.isequal` | `x`, `y` (lists of automata), `bindsX`, `bindsY` (per component pairs of a component, `0` for a global input, and an index), `tol` | `value`: `StoredLocation.isequalParallelFloat_within` (`isequalParallelFloat_exact` at `tol` 0) |
| `conZonotope.containsExact` | `Z` (`{"n", "m", "c", "G", "A", "b"}`, the matrices row by row), `p`, `tol` | `value`: exact factors prove `p` in `Z` (`HostConZonotope.containsCertified_sound` at `tol` 0, `_near` at any) |
| `conZonotope.isFullDimExact` | `Z`, `tol` | `value`: exact factors prove an interior point (`HostConZonotope.isFullDimCertified_sound`) |
| `conZonotope.provedPoints` | `Z`, `points`, `factors` (the solver's, a row per point), `tol` | `P`: the points, `null` unless exact factors prove each in `Z` up to `tol` (`ExactConZonotope.pointsCertified_near`) |
| `zonoBundle.isFullDimExact` | `members`, `Z` (their intersection as the solver sees it), `tol` | `value`: an interior point of the members' intersection (`HostConZonotope.isFullDimBundleCertified_sound`) |
| `conZonotope.heldCertified` | `S` or `members` (of a bundle), `T`, `reach`, `beta`, `gamma` (a row per factor of `S`), the weights of the constraints of `S`: `M` (a row per coordinate), `N` (per constraint of `T`), `P`, `Q` (per factor of `T`); optional `shift` of `S` | `value`: every point of `S` is at most `reach` from one of `T` in every coordinate, by the factors `beta + gamma x` (`ExactConZonotope.heldCertified_near`); `false` proves nothing |
| `zonoBundle.provedPoints` | `n`, `members`, `points`, `factors` (of all members), `tol` | the same for the members' intersection |
| `conPolyZono.isFullDim` | `cPZ` | `value`: `ConPolyZono.isFullDim`, only `true` is certain (`isFullDim_sound`) |
| `ellipsoid.containsExact` | `E` (`{"n", "Q", "q"}`, `Q` row by row), `S` (`{"c"}`, `{"c", "G"}`, `{"inf", "sup"}` or `{"c", "Q"}`), `tol`, `weights?` | `value`: `Ellipsoid.containsExact_sound`; with `weights` `containsWeighted_sound` |
| `ellipsoid.provedPoints` | `E`, `points`, `w` (`Q w = p - q` for each), `tol` | `P` (`Ellipsoid.pointsCertified_near`) |
| `ellipsoid.isIntersectingExact` | `E`, `E2`, `tol` | `value`: `false` is the proof here (`Ellipsoid.meetsShifted_apart`) |
| `ellipsoid.meetHeld` | `R`, `Es` (ellipsoids as `E`), `cuts` (`{"a", "ends": [lo, hi]}`, the halfspaces `aᵀ x ≤ hi`), `weights` (those of `Es` first) | `value`: `R` holds the common points; the first of `Es` is above every `lo` (`Ellipsoid.meetHeld_sound`, `Ellipsoid.liesAbove_sound`) |
| `ellipsoid.heldByBox` | `E`, `Z` (`{"c", "G"}`, `n` generators, `c` the center of `E`) | `value`: `Z` holds `E` (`Ellipsoid.heldByBox_sound`) |
| `ellipsoid.isBadDirExact` | `E`, `E2`, `l`, `tol` | `value`: `Ellipsoid.isBadDirExact_sound` |

The programs of a shadow (`Ops/SpectraShadowVerdictOps.lean`): `S` as in `spectraShadow.` above, `H` the linear rows
`{"n", "A", "b", "Ae", "be"}` of its inequality, checked against `S`. The bounds need rows that are the whole
inequality, or with semidefinite blocks a dual matrix per direction in `duals`: row by row, each entry `"p/q"` in
hexadecimal (`"-1f/20"`), `null` for none. A matrix is checked over the rationals (`SpectraShadow.dualCertificate_outer`:
symmetric, positive semi-definite, `⟨Aₗ, Y⟩ = -dᵀGₗ`, or `= 0` with `⟨A₀, Y⟩ < 0` for the empty set); without one that
passes, nothing is proved. The axes go `e₁, -e₁, e₂, ...`. The variables in `hint`, `hints` are only proposals.

| op | fields | reply |
| --- | --- | --- |
| `spectraShadow.supportFunc` | `S`, `H`, `duals`, `d` | `value`, `null` where no bound is proved; `empty` (`SpectraShadow.supportCertified_outer`) |
| `spectraShadow.interval` | `S`, `H`, `duals` along the axes | `inf`, `sup` with `null` where no bound is proved, `empty` |
| `spectraShadow.isBounded` | `S`, `H`, `duals` along the axes | `value` (`SpectraShadow.boundedCertified_sound`) |
| `spectraShadow.contains` | `S`, `H`, `hints`, `p`, `reach` | `value`: a point of `S` at most `reach` from `p` per coordinate (`SpectraShadow.containsCertified_near`), with blocks too |
| `spectraShadow.isFullDim` | `S`, `H`, `hint`, `tol` | `value`: an interior point (`SpectraShadow.interiorCertified_sound`), with blocks too |
| `spectraShadow.polytope` | `S`, `H`, `type`; for `outer` the rows `d` and `duals`; for `inner` the rows `points`, their lists of `hints` and `reach` | `value`: per row of `d` the bound or `null`, or whether the point is at most its `reach` from `S` |
| `spectraShadow.provedPoints` | `S`, `H`, `points`, `hints` (a list per point), `reach` | `P`: the points, `null` unless each is proved at most `reach` from `S` (`SpectraShadow.pointsCertified_near`) |
| `spectraShadow.representsa` | `S`, `H`, `duals` along the axes (one for `emptySet`), `type` (`emptySet`, `point`, `origin`), `hints`, `p`, `tol` | `value` (`SpectraShadow.pointCertified_sound`; `emptySet` by the support function) |
| `spectraShadow.zonotope` | `S`, `H`, `duals` along the variables | `Z`: `{"c", "G"}`, `G` one generator after the other; `null` where the variables are not proved bounded (`SpectraShadow.zonotopeCertified_outer`) |

Functions that are the same (`Ops/SameFunctionOps.lean`), trees as in `nonlinearSys`, and points of polynomial
zonotopes: a hint is `{"a", "ind", "C"}`, a candidate for the factors (dependent ones first), the factors that are
free and an approximate inverse of their slopes, row by row.

| op | fields | reply |
| --- | --- | --- |
| `nonlinearSys.isequalExact`, `nonlinearReset.isequalExact` | `n`, `m`, `f`, `g`, `tol?` | `value`: the lists are pairwise the same functions up to `tol`, 0 without it (`DynExpr.sameFunction_within`; `sameFunction_eval` at 0) |
| `levelSet.isequalExact` | `n`, `f`, `ops`, `g`, `ops2` | `value`: the same constraints in any order (`LevelSet.isequalTrees_exact`) |
| `levelSet.compactExact` | `n`, `f`, `ops` | `ops` of the constraints that are left, the first ones; `empty` for `1 <= 0` (`LevelSet.compactTrees_exact`) |
| `polyZonotope.containsExact` | `P`, `y`, `hints` | `value` (`PolyZonotope.containsCertified_sound`) |
| `polyZonotope.isPolytope` | `P` | `value`: one dimension, or no factor in two dependent generators (`PolyZonotope.isPolytope_sound`) |
| `conPolyZono.containsExact` | `cPZ`, `y`, `hints` | `value` (`ConPolyZono.containsCertified_sound`) |
| `conPolyZono.provedPoints` | `cPZ`, `points`, `factors` (dependent ones first), `tol` | `P` (`ConPolyZono.pointsCertified_near`) |
| `linearSysDT.conformExact` | `A`, `C`, `X0`, `x0`, `tol`, `samples`; optional `B`, `c`, `D`, `k`, `E`, `F`, `U`, `W`, `V`, `u` (a row per step) | `value`, a flag per sample `{"k", "y", "a"}`: the factors `a` (`X0`, then `U`, `W`, `V` step by step) prove the outputs `y` at step `k`, `null` where not measured (`LinearSysDT.conformCertified_sound`) |
| `linearSysDT.falsifyRun` | `A`, `C`, `m`, `H` (rows), `x0`, `u` (a row per step, the last read by the output); optional `B`, `c`, `D`, `k`, `unsafe` | `value`: the output at the last step is in `H` (`unsafe`), else out of it (`LinearSysDT.falsifyExact_sound`) |
| `nonlinearSysDT.falsifyRun` | `n`, `m`, `p` (depth), `f`, `g` (trees), `H`, `x0`, `u`; optional `unsafe` | the same (`NonlinearSysDT.falsifyDynExpr_sound`) |
| `nonlinearSys.falsifyRun` | as `nonlinearSysDT.falsifyRun`, and `timeSteps` (one less than `u`), `taylorTerms`, `zonotopeOrder`, `linearStep`, `enlarge`, `fuel` | the same for the run with each input held over its step, which exists (`NonlinearSys.falsifyTreesFloat_sound`) |

Fixtures 29423-29455 of `requests.jsonl` and 29723-29755 of `requests-unsound.jsonl`: `provedPoints`,
`falsifyRun`, `nonlinDASys.newtonTest` with `inverse`, `heldCertified`, `meetHeld` and `Interval.holdsRows`.

## Checks of an answer

CORA.cpp answers through a decomposition or a program that the oracle does not repeat. These ops check the answer
exactly over ℚ, with witnesses where needed, and reply `{"value"}`; each runs the definition of the same name, and
its theorem `<name>_sound` says what `true` proves. Every dtype; fixtures 36000-36099. `n` is the dimension, `tol`
a tolerance, a matrix a list of rows, and vectors of a family are listed one per row.

| op | fields besides `n`, `tol` |
| --- | --- |
| `ellipsoid.checkRadius` | `Q`, `r`, `v` |
| `ellipsoid.checkQuadForm` | `Q`, `p`, `value`, `form` (`norm` or `distance`) |
| `ellipsoid.checkGram` | `Q`, `G` |
| `ellipsoid.checkVolume` | `Q`, `v` |
| `ellipsoid.checkRank` | `Q`, `V`, `W`, and `t` instead of `tol` |
| `ellipsoid.checkStrip` | `Q`, `q`, `C`, `y`, `phi` or `V`, `R` (`{"Q", "q"}` or `null`), `a`, `b` |
| `ellipsoid.checkLevelSet` | `Q`, `q`, `F` |
| `ellipsoid.checkPolygon` | `Q`, `q`, `V` |
| `ellipsoid.checkHyperplaneDist` | `Q`, `q`, `a`, `beta`, `d`, `al`, `au`, `sl`, `su` |
| `zonotope.checkVolume` | `G`, `v` |
| `zonotope.checkRank` | `G`, `V`, `W` |
| `zonotope.checkOrthVectors` | `G`, `V` |
| `zonotope.checkBoundaryPoint` | `c`, `G`, `x`, `dir`, `beta`, `l` |
| `zonotope.checkCapsule` | `c`, `G`, `cc`, `g`, `r`; at most 16 generators |
| `probZonotope.checkGenerators` | `S`, `F`, `m` |
| `probZonotope.checkZonotope` | `S`, `m`, `cm`, `Gm`, `c`, `G` |
| `probZonotope.checkInterval` | `S`, `m`, `cm`, `Gm`, `F`, `inf`, `sup`, `s?` |
| `probZonotope.checkMax` | `S`, `m`, `v` |
| `polytope.checkDistance` | `A`, `b`, `p`, `d`, `x`, `mu` |

## Self-test

```sh
sh experiments/oracle/selftest.sh                       # the linked exe
ORACLE="lake env lean --run src/CORALean/Examples/Oracle.lean" \
  sh experiments/oracle/selftest.sh                      # the interpreter
```

Runs the oracle on `requests.jsonl` (every op, every dtype family, the error
cases, and a `fixedpoint` value fed back as a later request's input, checking
the round-trip the module docstring promises), diffs the output against the
committed `expected.jsonl`, and runs `check_sound.py`.

`check_sound.py` is an independent, exact-`Fraction` check, stdlib only. It checks that a sample of
the `ok` responses really enclose what they claim to: the box and zonotope ops through exact rational
arithmetic, the elementary functions through `decimal`. It also checks that every op `ping` lists is
used by some request.

## Values that only steer: `balanceScale`, `suggestExpm`, `horizonStep`, `verifyZonotope…`

The choices CORA.cpp makes in doubles before a proven computation, replied bit for bit. A wrong
value can cost a verdict, never make a wrong one: the computation they feed is proven for any value.

| op | fields | reply |
| --- | --- | --- |
| `linearSys.balanceScale` | `A` (`n × n`), `vectors` (a start vector per row), `C` (`o × n`), `horizon` | `Krylov.balanceScaleFloat`, CORA.cpp's `priv_krylov_scale`: `exponents` of `S = diag(2^e)`, empty where none is taken; `nearest` only. Every diagonal scaling is sound (`LinearSys.IsTrajectory.diagScaling`, `LinearSys.inputReach_diagScaling`; fixtures 18541-18574, the refusal of the guaranteed dtypes 18541) |
| `linearSys.suggestExpm` | `M` (`n × n`) | `MatExp.suggestExpmFloat`, CORA.cpp's `priv_suggest_expm`: `E`; `nearest` only. It proposes witnesses and error bounds of the zonotope verification, which is sound for any (`LinearSys.verifyZonotopeRunFloat_sound`; fixtures 18526-18540, the refusal of the guaranteed dtypes 18526) |
| `global.horizonStep` | `timeStep`, `tStart` (optional, `0`), `tFinal` (doubles) | `Reach.horizonStep`, CORA.cpp's `horizon_step`: `timeStep`, the least double from `timeStep` on whose `steps` reach the horizon; `steps` `0` where the input gives no count. A proven reach is sound at any step size; the steps cover the horizon (`Reach.horizonStep_covers`; fixtures 18500-18525, 18600-18625) |
| `linearSys.verifyZonotopeInitError` | `A`, `x0`, `G0`, `C`, `specs`, `tFinal` (as `verifyZonotopePass`) | `LinearSys.verifyZonotopeInitErrorFloat`, the first error bound of CORA.cpp's zonotope verification (`…_pos`): `error`, `null` without a positive one; `nearest` only, as the three below. The verdict is `verifyZonotopeRun`'s, sound for any choice (`LinearSys.verifyZonotopeRunFloat_sound`); fixtures 19200, 19210, 19211 |
| `linearSys.verifyZonotopeRefine` | `q`, `specs`, `steps` (each `start`, `width` in cells, `error`, `set` `{c, G, r}` with `G` a list of columns, or `null`), `asked` and `open` (per specification the stretches `[from, to]` of cells before and after the pass), `error`, `factors` | `LinearSys.verifyZonotopeRefineFloat`, the search after a pass (`…_next`, `…_progress`): the distances `go`, `gi`, `fo`, `fi`, each `value` and `step`, and one of `next` (the error bound), `witness` (`spec`, `step`, `furthest`), `spent`, `failed`; fixtures 19201, 19212-19216 |
| `linearSys.verifyZonotopeWitnesses` | as `verifyZonotopeInitError`, `B`, `uc`, `GU`, one `spec`, the step `t0`, `t1` | `LinearSys.verifyZonotopeWitnessesFloat` (`…_mem`): `witnesses`, the candidates of a violation in order, each `t`, `b`, `beta`; fixtures 19202, 19217, 19218 |
| `linearSys.verifyZonotopeDistance` | `q`, `set`, `spec`, `rho` (the radius of the inner approximation), `certify` | the distances of one set to one specification: `containment` (`LinearSys.sub_le_verifyContainmentFloat`), `innerExcess`, `innerGap`, `hullLength` (`null` without a point), `meets`. With `certify` also `programs`, each `name`, the solver's `value` and its proved bounds `lower`, `upper`, `empty` (`IndexedProgram.certify_encloses`); fixtures 19203, 19219-19221 |
