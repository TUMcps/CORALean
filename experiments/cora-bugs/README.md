# CORA bug witnesses run in MATLAB

Each `cora-issue` note of `references/coverage/` (one per entry of `experiments/paper/cora-bugs.json`)
ends with a line `MATLAB R2024b, CORA v2026.1.0 (904a444): <observed output>`. This directory holds
the scripts that produced it and the record.

* `R.m` — the harness: `R(id, code)` evaluates the MATLAB statements `code` (which set `out`), catches
  an error and prints `RES|id|output`.
* `runs/run01.m` … `runs/run34.m` — the batches, in the order they were run, errors of the invocation
  included (a batch that failed because of a wrong call was repeated in a later one). Run one with
  `matlab -batch "run('experiments/cora-bugs/runs/run01.m')" | grep '^RES'`; CORA must be on the path
  (`installCORA`). `em/encloseMany.m` and `em/filterOut.m` are copies of the zonotope methods, which MATLAB cannot dispatch
  on a cell; `em/priv_zonotopeContainment_ellipsoidSamplingDual.m` is the private function with its
  one undefined variable repaired (`Z2` to `Z`, l. 86), to see what it computes once it runs. `run16.m`
  re-runs the eight rows the first batches did not reproduce, at the entry points that reach their
  code; all eight are `confirmed` now, five of them with a different claim than the note first made.
* `runs/run18.m` — `neuralNetwork/verify` (`'zonotack'`) on random 2-input ReLU networks of CORA.cpp's
  witness search, run four times (`repair = {}`, then `{'dummy'}`, `{'stale'}`, `{'center'}`).
  `nn/witnessNets.py SEED...` writes `nn/witnessNet.m` (weights, the bound `t` of the unsafe set,
  a sampled unsafe input), `nn/runWitness.m` runs one network, `nn/patchVerify.m` applies one of
  CORA.cpp's repairs to a temporary copy of `@neuralNetwork`, and `nn/CHECKS_ENABLED.m` shadows CORA's
  macro to `false`.
* `runs/run19.m` — `@nnActivationLayer/evaluateZonotopeBatch` under an interval center: a one-layer
  example whose output set misses the image of `x = 0`, then `verify` on networks 7, 25, 43
  (`'v2-input'`) and 5, 40, 53 (`'v2'`), run with `repair = {}`, `{'offset'}` and
  `{'dummy', 'stale', 'center', 'offset'}`. `nn/patchOffset.m` puts a copy of `@nnActivationLayer`
  first on the path whose `notdDimsIdx` is taken before `dDimsIdx` is cut to its first `dn` rows.
* `runs/run21.m` — `location/potInt`: the unsafe set of the next location is verified at a step that ends on the
  guard, and not at another step.
* `runs/run22.m` — `linearSys/post` with `'wrapping-free'` under a constant input: the first time-point set that misses the
  state, and the same run with `'standard'`.
* `runs/run23.m` — the SpaceEx converter, both directions, on the small models of `spaceex/`; `spaceex/sxModel.m` converts one
  into a temporary folder and returns the object.
* `runs/run24.m` — matrix sets and `partition`: sum, plots, one entry, the center of the current cell, an interval.
* `runs/run25.m` — `conPolyZono` bounds by `'quadProg'`, all vertices of a flat interval, a union with another class.
* `runs/run26.m` — `linearSys` with a disturbance, a noise and a feedthrough: `verify` by the support function, the outputs of `reachInner`.
* `runs/run27.m` — set operations in their options: support vectors, pairs of classes, norm zonotopes, random points, empty products.
* `runs/run28.m` — `polygon` quadratic map and reduction, the volume of a mirrored polynomial zonotope, a one-dimensional density.
* `runs/run29.m` — the functions that solve semidefinite programs: ellipsoid conversions, unions, intersections and sums, the gains
  of the observers of `linearSysDT` (run from copies under other names, which print the code of every solve).
* `runs/run30.m` — the classes ported last to CORA.cpp: zoo, parametric and probabilistic linear systems, DAE output
  sets, the hyperplane map, Markov chains and the traffic simulation, two spectrahedral shadows, the power system
  converter. Run it on a copy of CORA, which writes generated files into its models folder.
* `runs/run31.m` — the road and traffic-prediction code, the CommonRoad and CommonOcean converters, `falsify`, the
  gradient of the STL robustness, two containment checks. Run it on a copy of CORA.
* `runs/run32.m` — the car models, the traffic modes and two functions of spectrahedral shadows. `traffic/smallCar.m`
  is CORA's `initCar` on a small grid. Run it on a copy of CORA.
* `runs/run33.m` — the mixed-integer encodings `dynamicsEncodingMILP` and `robustnessEncodingMILP`, and the reset input of
  `location/simulate`. The programs are solved by `intlinprog`; a feasible answer is solved again with its integers
  rounded. Run it on a copy of CORA.
* `runs/run34.m` — extreme numbers (`reduce` with `'methF'` on a flat zonotope, `sin`, `cos` and `center` of
  intervals) and the zonotope bundle of a constrained zonotope with a fixed factor.
* `results.tsv` — the record: coverage row, status (`confirmed`, `partly confirmed`, `not reproduced`,
  `not run`) and the observed output, as written into the notes. The status is also the `matlab` field
  of `cora-bugs.json`.

A row is `not run` when no concrete input exists in the note or the witness was not constructed; the
output is then a reason. `not reproduced` means MATLAB did something other than the note claims (the
note says what). The MATLAB runs used SDPT3 (YALMIP), not MOSEK or SeDuMi: `sedumi` is not installed here.
