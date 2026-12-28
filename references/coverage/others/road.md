# others/@road

CORA methods of `discrDynamics/ProbOccupancyPrediction/@road/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `createPath` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `deviationProbability` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `display` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/@road/display.m` (l. 27) reads `obj.discretization`, which a road does not have, so it fails. No Lean witness, display is outside the model (run in MATLAB, see Details) |
| `intersection` | — | — | road segments for the probabilistic occupancy prediction are not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/@road/intersection.m` (l. 83, 153) skips pairs of segments and of deviations farther apart than `rComb` and `r` (l. 43-44), radii of the other car alone. The database is computed up to `rEgo + rCarComb` and holds positive entries there, so the probability is too small. No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `intersectionAlexander` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `intersection_database` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `plot` | out-of-scope | n/a — plotting/display |  |
| `plot3Lanes` | out-of-scope | n/a — plotting/display |  |
| `plotCrossing` | out-of-scope | n/a — plotting/display |  |
| `plotPath` | out-of-scope | n/a — plotting/display |  |
| `plotVehSeg` | out-of-scope | n/a — plotting/display |  |
| `road` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `segCenter` | — | — | road segments for the probabilistic occupancy prediction are not modelled. cora-issue — CORA's `discrDynamics/ProbOccupancyPrediction/@road/segCenter.m` (l. 68) overwrites the array `angle` by the heading of the first segment, so the second segment fails. No Lean witness, roads and traffic prediction are not modelled (run in MATLAB, see Details) |
| `segData` | — | — | road segments for the probabilistic occupancy prediction are not modelled |
| `segPolytope` | — | — | road segments for the probabilistic occupancy prediction are not modelled |

## Details

**`intersection` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): two straight roads of 6 m segments, 4.7 m apart, with fArray_unitTest.mat: intersection_database gives 0.3125 at the centers, intersection returns 0 (the filter radius is 4.59 m) (confirmed).

**`segCenter` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): segCenter(createPath(road(4,5,2),[0 0 0],0,5),[2 3],[1 2]) errors: Index exceeds the number of array elements (confirmed).

**`display` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): display(road(4,5,7)) errors: Unrecognized field name "discretization" (confirmed).
