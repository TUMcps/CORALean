# others/@simulation

CORA methods of `discrDynamics/ProbOccupancyPrediction/@simulation/`, one row each, and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `get` | out-of-scope | n/a — matlab-runtime | field getter |
| `initialProbability` | — | — | the probabilistic traffic simulation over Markov chains is not modelled |
| `plot` | out-of-scope | n/a — plotting/display | cora-issue — CORA's `@simulation/plot.m` (l. 30-45) reads `Obj.markovchain` and `Obj.probabilityDistribution`, which no `simulation` has, so every call fails. No Lean witness, plotting is outside the model (run in MATLAB, see Details) |
| `set` | out-of-scope | n/a — matlab-runtime | field setter |
| `simulate` | — | — | the probabilistic traffic simulation over Markov chains is not modelled. cora-issue — CORA's `@simulation/private/priv_driving.m` (l. 61) skips the step of the Markov chains at the last time step, so `simulate` returns zeros there. `priv_speedRestriction.m` (l. 45) passes a cell to `input2acceleration_old`, so every `simulate` fails; the `priv_driving` slip is seen only in the private function. No Lean witness, the traffic simulation is not modelled (run in MATLAB, see Details) |
| `simulateOptimized` | — | — | the probabilistic traffic simulation over Markov chains is not modelled. cora-issue — CORA's `@simulation/private/priv_drivingOptimized.m` (l. 83) drops probabilities below `10/N` for `N` state-input pairs without normalizing. `priv_avgVelocityOnPath.m` (l. 38) counts cell velocities from 0, not from the lower bound of the partition. In the mode `laneChanging`, `priv_singleStepDrivingOptimized.m` (l. 75) passes indices to `priv_freeDriving`, so it fails. `priv_laneChangingOptimized.m` (l. 79-97) takes the share `p` from the left lane after reducing it, so `p^2` is lost. `priv_roadCrossingOptimized.m` (l. 51-55) fails for `xSegment < 6`. No Lean witness, the traffic simulation is not modelled (run in MATLAB, see Details) |
| `simulation` | — | — | the probabilistic traffic simulation over Markov chains is not modelled |

## Details

**`simulate` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): priv_freeDriving on 4 cells, 2 inputs, 2 steps returns total probabilities 1, 1, 0 (private functions, run from copies). Also: simulate(sim) errors: Undefined function 'lt' for input arguments of type 'cell' (confirmed).

**`simulateOptimized` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for 4 cells with velocities in [1, 3], 2 inputs, 2 steps and nothing moving, the total probabilities are 1, 1, 0, and the average velocity of the first segment is 0.5, where it is 1.5. Also: in the mode 'laneChanging' it errors: Dot indexing is not supported for variables of this type. With that call repaired in a copy, the total probabilities of both lanes are 0.99999454, 0.99998909 and 0.99998365 after 1, 2 and 3 steps. In the mode 'roadCrossing', xSegment = 5 errors: Index in position 1 is invalid; xSegment = 6 runs (confirmed).

**`plot` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): plot(simulateOptimized(sim)) errors: Unrecognized field name "markovchain" (confirmed).
