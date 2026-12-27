# others/spaceex2cora

CORA files of `converter/spaceex2cora/`, one row per `.m` file however deep (`private/` helpers have none), and where CORALean answers them. Conventions, states and the out-of-scope reasons are in [../README.md](../README.md). The group `others` is shown in the paper only as one bar, so there is no per-class figure.

**CORALean counterpart:** none.

| Method | State | In CORALean | Note |
|---|---|---|---|
| `AssignTemplate` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `CollectVariables` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `ComputeBaseComponent` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `ComputeNetworkComponent` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `FormalizeBaseComponent` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step5/FormalizeBaseComponent.m`: the flat conversion of a component with more than one local output stops with an error, among CORA's own test models `test_hybrid_parallel_twocomp1`, `_twocomp2` and `_threecomp`. A crash; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `InstantiateBC` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `InstantiateComponents` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `InstantiateNC` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `ParseTemplates` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `ProductMerge` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `SX2structHA` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `StructHA2file` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `applyMappingToCondition` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `applyMappingToEquation` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `applyRenames` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step3/applyRenames.m` renames the variables only. A label keeps the name of its template, so transitions whose labels the network maps to one name are not synchronized; and the local variables of two instances of one component keep one name, on which the flat conversion fails; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `applySymMapping` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `automatonProduct` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step4/automatonProduct.m` (l. 85-114) adds the transitions of both automata one by one, `[T1 T2]`, and never reads their labels. Transitions that share a label must be taken together; the flat automaton takes each alone, so the joint jump is missing and jumps appear that the model forbids; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `classifyVariablesFlat` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `classifyVariablesParallel` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step5/classifyVariablesParallel.m` keeps no input that no component gives, and `phase2/data2ParallelHA.m` (l. 460) then binds each to the global input 1 (`iBinds{i} = [0 1]`). Two independent inputs become one, so the set of the converted model misses the states where they differ; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `createBClist` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `data2NonLinSys` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `data2ParallelHA` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase2/data2ParallelHA.m` (`aux_fullspaceString`, l. 505 ff.) reads a location without an invariant as the complement of its guards. Its comment gives the reason: the reach analysis has to leave the location. In SpaceEx a run may stay where nothing forces the jump, so the runs that stay are missing. An invariant that only bounds an input is dropped by `eq2set` and then read the same way; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `eq2linSys` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step5/eq2linSys.m` (and `eq2linSysFlat.m`) loops over the declared states and never looks at an assignment to another name, so a misspelled reset is lost, as in CORA's own `models/SpaceEx/deepPHA.xml`, l. 19; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `eq2linSysFlat` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `eq2set` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step5/eq2set.m`: an invariant that bounds an output which it also defines becomes the empty set, and a guard on an output never holds. The flow of the location is then left at once; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `outputMatrices` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `outputMatricesComp2Comp` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/step5/outputMatricesComp2Comp.m` finds the equation of the `i`-th output by its name (`idxOutputEq`) and then takes the right side `inv.exprRight(i)`, the `i`-th equation of the invariant. Unless the equations stand in the order of the outputs, a component passes the wrong output to the next one; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `parseAssignment` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase1/auxiliary/parseAssignment.m` splits an equation at `=`, `==` or `:=`; one with `<=` is skipped or misread, and `eq2linSys.m` (l. 117) then assumes the derivative 0. The nondeterministic flow becomes a constant; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `parseCondition` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `parseForbidden` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase3/auxiliary/parseForbidden.m` (l. 56) reads the next line from `fileDesc`, which is no argument of the function (`parseInitial.m` has it). A crash; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `parseInitial` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `parseSpaceExConfig` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/phase3/parseSpaceExConfig.m` reads a line at the end of its loop `while ~feof(configFile)` (l. 58), so a last line without a line break after it is read and never used. A time horizon there is lost, and a forbidden region gives an error; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `printDynamicsFile` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `printMatrixConverter` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `replaceImagVarnames` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `resolveBinds` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `spaceex2cora` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation); cora-issue — CORA's `converter/spaceex2cora/spaceex2cora.m` (l. 119, 121) calls `strlen`, which MATLAB does not have, if an output folder and a configuration file are given. A crash; no Lean witness, the converter is outside the model (run in MATLAB, see Details) |
| `splitByAmpersand` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `str2symbolic` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |
| `xml2struct` | out-of-scope | n/a — io/conversion-to-matlab-objects | step of the SpaceEx XML to CORA conversion (parsing, instantiation, equations or file generation) |

## Details

The models are those of [`experiments/cora-bugs/spaceex`](../../../experiments/cora-bugs/spaceex), the run is `run23.m`.

**`automatonProduct` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): the flat automaton of `same_label.xml` has 2 transitions; (5,0) is in the guard of the first, (0,5) in that of the second, where the model needs x >= 5 and z >= 5 (confirmed).

**`FormalizeBaseComponent` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): converting `order.xml` as a flat automaton errors: Too many input arguments (confirmed).

**`outputMatricesComp2Comp` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `order.xml` with y2 == 2*x and y1 == 3*v gives the output matrix `[2 0;0 3]` for (y1, y2); right is `[0 3;2 0]` (confirmed).

**`classifyVariablesParallel` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `inputs.xml` with x' == u1 and z' == u2 binds both components to `[0 1]` (confirmed).

**`applyRenames` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `labels.xml` maps `go` and `start` to `go`, and the transitions keep the labels go and start; `local.xml` as a flat automaton errors: Error in converter spaceex2cora (confirmed).

**`eq2set` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `cond.xml` with the invariant y == 2*x & y <= 4 gives an invariant of the class emptySet; right is x <= 2 (confirmed).

**`data2ParallelHA` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `stay.xml` (x' == 1, guard x >= 5, no invariant) and `uinv.xml` (invariant u <= 1 on the input): x = 6 is outside of the invariant of both (confirmed).

**`parseAssignment` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `rflow.xml` with the flow x' <= 1 gives A = 0, B = 0, c = 0 (confirmed).

**`eq2linSys` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `typo.xml` with the reset vv := -0.5*v, vv not declared, gives the identity as the reset, parallel and flat (confirmed).

**`parseSpaceExConfig` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `last_line.cfg`, which ends with its forbidden line, errors: Output argument "configSpecs" (and possibly others) not assigned a value; the same with one more line gives 2 specifications (confirmed).

**`parseForbidden` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): `two_lines.cfg` errors: Unrecognized function or variable 'fileDesc' (confirmed).

**`spaceex2cora` — MATLAB run.** MATLAB R2024b, CORA v2026.1.0 (904a444): converting `stay.xml` with an output folder and `not_last_line.cfg` errors: Undefined function 'strlen' (confirmed).
