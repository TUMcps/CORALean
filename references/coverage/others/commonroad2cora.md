# others/commonroad2cora

CORA files of `converter/commonroad2cora/`, one row per `.m` file however deep (`private/` helpers have none), and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `commonroad2cora` | out-of-scope | n/a — io/conversion-to-matlab-objects | CommonRoad XML scenario to CORA objects. cora-issue — CORA's `converter/commonroad2cora/commonroad2cora.m` reads the points of a polygon shape as global coordinates (l. 713-724), so a moving obstacle of that shape misses its trajectory. It bounds the gap between lanes of one direction by a bow tie (l. 329, 354), so half of the gap stays in the road boundary. It writes the attributes of goal `k` to `goalSet{i+1}` (l. 506-528), so the goals overwrite each other. No Lean witness, converters are outside the model (run in MATLAB, see Details) |

## Details

**`commonroad2cora` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): a triangle about the origin with a trajectory to x = 10, 20, ..., 70 gets sets centered at x = 0. Lanes y in [0,4] and [5,8] of 10 m give a boundary of area 31, outside the road are 26. Of two goals the first has the time [0.5,0.6] of the second (file: [0.1,0.2]), the second none (confirmed).
