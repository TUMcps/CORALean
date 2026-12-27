# others/cora2spaceex

CORA files of `converter/cora2spaceex/`, one row per `.m` file however deep (`private/` helpers have none), and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `cora2spaceex` | out-of-scope | n/a — io/conversion-to-matlab-objects | CORA hybrid automaton to a SpaceEx XML file; cora-issue — CORA's `converter/cora2spaceex`: `priv_assignment_cora2spaceex.m` writes a reset without its input term, `priv_transition_cora2spaceex.m` (l. 40) writes the label as an attribute where the format, and CORA's own reader, have an element, and the invariant `fullspace` is refused. The written model is another system; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |

## Details

The models are those of [`experiments/cora-bugs/spaceex`](../../../experiments/cora-bugs/spaceex), the run is `run23.m`.

**`cora2spaceex` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): a reset x := x + `[1;0]`*u with the label go comes back with B = `[0;0]` and an empty label; the invariant `fullspace(2)` errors: Given invariant set class not supported (confirmed).
