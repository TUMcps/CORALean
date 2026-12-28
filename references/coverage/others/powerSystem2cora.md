# others/powerSystem2cora

CORA files of `converter/powerSystem2cora/`, one row per `.m` file however deep (`private/` helpers have none), and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `loadPowerSystemCase` | out-of-scope | n/a — io/conversion-to-matlab-objects | loads a power-system case file |
| `powerSystem2cora` | out-of-scope | n/a — io/conversion-to-matlab-objects | power-system case to a CORA nonlinear DAE system, generating a MATLAB file. cora-issue — CORA's `private/priv_symPowerVariables.m` (l. 106) sets the voltage of a faulty generator bus `k` to `y(1)` instead of `y(k)`, so for `k > 1` no equation depends on `y(k)` and the equations are singular. No Lean witness, the converter is not modelled (run in MATLAB, see Details) |

## Details

**`powerSystem2cora` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): for a 4-bus grid with generators at buses 1 and 2 and bus.fault = 2, the 8 constraint equations depend on y(1) but not on y(2) (confirmed).
