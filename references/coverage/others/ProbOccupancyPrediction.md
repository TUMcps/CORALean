# others/ProbOccupancyPrediction

CORA functions and classes of `discrDynamics/ProbOccupancyPrediction/` outside `@road/`, `@simulation/` and the example inputs `scenarios/`, `velocityProfiles/` and `vehicleModels/` (the traffic-prediction case study), one row per file, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `Car` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `Rectangle` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `calculateCrashProbability` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/calculateCrashProbability.m` (l. 99, 103) calls `cellCenter` on a struct of segments, which only `partition` defines, so every call fails. It has the radius filter of `@road/intersection.m` too (l. 113, 173). No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `carReach` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/carReach.m` (l. 92-93) sets the sampled input in `params.uLocTrans` and `params.Uloc`, which `hybridAutomaton/simulate` ignores, so every run has the input 0. It asks `initCar` for six outputs (l. 33), which returns five. No Lean witness, the traffic-prediction case study is not modelled (run in MATLAB, see Details) |
| `carReach_reach` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/carReach_reach.m` (l. 81) starts a decelerating input in location 3, which is the speed limit of `initCar` (`B = 0`) and not braking (location 4), so the reachable sets miss the braking runs. With `initCar` it fails, as it reads `params` from the third output (l. 29). No Lean witness, the traffic-prediction case study is not modelled (run in MATLAB, see Details) |
| `convertInteractionMatrix` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `crashCheck` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `getPolytopeForSegment` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/getPolytopeForSegment.m` (l. 57-60) passes the transposed corner matrix to `polytope`, so the set has 4 dimensions instead of 2. No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `getSegmentsForManeuver` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/getSegmentsForManeuver.m` (l. 96) takes the heading of a segment as `asin(dy)`, which holds only for segments of length 1. No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `getSegmentsForPath` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `initBicycle` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/initBicycle.m` (l. 67-69) builds each guard as `interval([l; v]')`, one matrix argument, so the interval is a 2x2 matrix set and `transition` (l. 72) errors. No Lean witness, the traffic-prediction case study is not modelled (run in MATLAB, see Details) |
| `initCar` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `interaction` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `intersectionDatabase` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `plotHisto` | out-of-scope | n/a — plotting/display |  |
| `plotHistobars` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/plotHistobars.m` (l. 48) calls `plot(IH,[1 2],'grayFrame')`, no valid plot option. No Lean witness, a plot is outside the model (run in MATLAB, see Details) |
| `plotIntersectionCombinations` | out-of-scope | n/a — plotting/display |  |
| `plotPositionDistribution` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/plotPositionDistribution.m` (l. 43) calls `extreme` on a `polytope`, which does not exist. No Lean witness, a plot is outside the model (run in MATLAB, see Details) |
| `rot2d` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `segmentCenter` | — | — | traffic-prediction case study built on the Markov chains; not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/segmentCenter.m` (l. 55) overwrites `angle` by the heading of the first segment, so a second segment fails. It loops over all `nrOfDevSegments` entries of `devVector` (l. 64-66), so a shorter list fails too. No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `segmentData` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `start_carReach` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `start_carReach_reach` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `start_intersectionDatabase` | — | — | traffic-prediction case study built on the Markov chains; not modelled |
| `vehicleBodyDistribution` | — | — | traffic-prediction case study built on the Markov chains; not modelled |

## Details

**`segmentCenter` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for a straight path, segmentCenter(s,[2 3],[1 2],4,2) and segmentCenter(s,2,1,4,3) both error: Index exceeds the number of array elements (confirmed).

**`getPolytopeForSegment` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): dim(getPolytopeForSegment(s,2,3,8,4)) is 4 for a straight path (confirmed).

**`getSegmentsForManeuver` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for the line from (0,0) to (20,2) with segments of length 5, the first heading is 0.5236 and atan2 gives 0.0997 (confirmed).

**`calculateCrashProbability` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): calculateCrashProbability(c,c,fArray,'car') for a Car c errors: Undefined function 'cellCenter' for input arguments of type 'struct' (confirmed).

**`plotHistobars` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): plotHistobars(partition([0 10],5),[.1 .2 .3 .3 .1]) errors: Data must be a single input of y-values or one or more pairs of x- and y-values (confirmed).

**`plotPositionDistribution` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): plotPositionDistribution(s,[1 0 0],1,2) errors: Undefined function 'extreme' for input arguments of type 'polytope' (confirmed).

**`carReach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): carReach with @initCar errors: Too many output arguments. With initCar's car on a small grid (experiments/cora-bugs/traffic/smallCar.m) the matrices of the inputs [-1, 0] and [0, 1] are equal (confirmed).

**`carReach_reach` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): carReach_reach with @initCar errors: Unrecognized method, property, or field 'tFinal' for class 'partition'. With initCar's car on a small grid (experiments/cora-bugs/traffic/smallCar.m) the run from position 1, speed 14, with u = -1 ends at speed 10.5 after 0.5 s, and the column of the cell with speeds [12, 16] gives the speeds [8, 12] the probability 0 and [12, 16] the probability 1 (confirmed).

**`initBicycle` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): [HA,options,stateField,inputField] = initBicycle() errors: Operands to the logical AND (&&) and OR (||) operators must be convertible to logical scalar values (confirmed).
