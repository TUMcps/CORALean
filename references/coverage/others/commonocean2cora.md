# others/commonocean2cora

CORA files of `converter/commonocean2cora/`, one row per `.m` file however deep (`private/` helpers have none), and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `commonocean2cora` | out-of-scope | n/a — io/conversion-to-matlab-objects | CommonOcean XML scenario to CORA objects. cora-issue — CORA's `converter/commonocean2cora/commonocean2cora.m` reads the points of a polygon shape as global coordinates, so a moving obstacle of that shape misses its trajectory. `obsmat(size(obsmat),:) = []` (l. 614) deletes rows `n` and 7, so a trajectory of fewer than 6 states fails. A moving obstacle with an occupancy set leaves `obsmat` unset (l. 571-620). The goals overwrite each other (l. 331-353). No Lean witness, converters are outside the model (run in MATLAB, see Details) |

## Details

**`commonocean2cora` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): a triangle about the origin with a trajectory to x = 10, ..., 70 gets sets centered at x = 0. A trajectory of two states errors: Matrix index is out of range for deletion; an occupancy set errors: Output argument "obsmat" not assigned. Of two goals the first has the time of the second, the second none (confirmed).
