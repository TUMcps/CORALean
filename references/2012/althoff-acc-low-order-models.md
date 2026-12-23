# Reachability Computation of Low-Order Models for the Safety Verification of High-Order Road Vehicle Models

```bibtex
@inproceedings{althoff2012reachability,
  author = {Althoff, M. and Dolan, J. M.},
  title = {Reachability Computation of Low-Order Models for the Safety Verification of High-Order Road Vehicle Models},
  booktitle = {2012 American Control Conference (ACC)},
  year = {2012}
}
```

**Source:** https://archive.air.in.tum.de/Main/Publications/Althoff2012b.pdf (the authors' copy, 8 pages, matching the proceedings' pp. 3559-3566, read in full; text extracted with `pypdf`; the CMU Robotics Institute lists the same paper at https://ri.cmu.edu/?p=7515). The section numbers are the paper's own Roman ones.  
**Inventory:** confirmed (the numbered items are Theorem 1, equations (1)-(3), Figures 1-5 and Tables I-IV; Sec. IV-A lists the three steps of a reachability step, Sec. IV-B derives the partial input solution, Sec. V the RRT steps)

The paper CORA cites for its autonomous-car models (`models/Cora/autonomousCar/`) and for
conformance checking by rapidly-exploring random trees (`conform`, `isconform` with `'RRT'`). It
verifies a planned maneuver by the reachable set of a six-state bicycle model with an uncertain
friction coefficient, and checks by RRTs that a 28-state multi-body model stays inside it once
the low-order model's initial set and disturbance are enlarged. Its own mathematics is
Theorem 1, the matrix exponential of a matrix zonotope with one generator, which is CORA's
`@matZonotope/expmOneParam`, and its use for the partial input solution; the reachability
scheme around it is restated from the earlier papers, and the rest is models and experiments.

## Results

| Result | What it says | In CORALean | Class |
|---|---|---|---|
| `Sec. II` | The fail-safe verification procedure: a maneuver is safe if the ego vehicle's occupancy meets no other's and stays on the road; every reference ends in a braking maneuver; new maneuvers branch off verified ones after `λ t_new`. | n/a — a procedure for a planner, no claim to formalize | `not-a-claim` |
| `Sec. III` | The low-order model (bicycle model with load transfer, Table I), the high-order 28-state model (Table II's initial values) and the tracking controller. | n/a — vehicle models; CORA's `models/Cora/autonomousCar/` | `not-a-claim` |
| `Sec. IV` | The exact reachable set `R^e([0, t_f])` under sensor noise `u(t) ∈ U` and friction `p(t) ∈ P`, and its over-approximation `R([0, t_f]) ⊇ R^e([0, t_f])`. | n/a — the problem statement | `not-a-claim` |
| `Eq. 1` | First-order Taylor expansion with the Lagrange remainder: `ẋ_i ∈ f_i(z*, w*, p) + ∂f_i/∂z (z - z*) ⊕ L_i(τ_k)`, `L_i` the set of Lagrange remainders. | n/a — restated; tracked as `Eq. 2` on [Althoff, Stursberg and Buss 2008](../2008/althoff-cdc-conservative-linearization.md) | `restated` |
| `Eq. 2` | Superposition over one step: `x(t_{k+1}) = e^{Ar} x(t_k) + ∫ e^{A(r-t)} v(t) dt`. | n/a — restated; the variation-of-constants formula, which [Althoff, Stursberg, Buss 2007](../2007/althoff-cdc-uncertain-parameters-inputs.md) uses in its Sec. VI | `restated` |
| `Sec. IV-A` | One reachability step in three: `R^h(t_{k+1}) = {e^{A(p)r} \| p ∈ P} ⊗ R(t_k)`, the convex hull with `R(t_k)`, then `⊕ R^i(r) ⊕ D`. | n/a — restated; tracked as `Alg. 1` on [Althoff, Stursberg, Buss 2007](../2007/althoff-cdc-uncertain-parameters-inputs.md) | `restated` |
| `Eq. 3` | `e^{A(β)r} ∈ Σ_{i=0}^η (A(β)r)ⁱ/i! ⊕ E(r)`, `E(r)` as in [23]. | [`ExpMatZonoEnclosure.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpMatZonoEnclosure.lean) — `MatExp.exp_mem_expMatZonoEnclosure`, for every member of a matrix zonotope, the remainder a box of the tail bound at the interval hull's dominating matrix | `correct` |
| `Thm. 1` | (Matrix Exponential Set, Single Parameter) For `𝒜 = {C + βG \| β ∈ [-1, 1]}`, `{e^{Ar} \| A ∈ 𝒜}` can be tightly overapproximated by `K(r) ⊕ E(r)`, `K(r)` the matrix zonotope with center `C_K = Σ_{l=0}^η D_l rˡ/l! + Σ_{l=1}^{⌊η/2⌋} G_K^{(2l)}` and generators `G_K^{(l)} = Σ_{i=l}^η F_i^{(l)} rⁱ/i!`, halved for even `l`, from `D_i = D_{i-1}C` and the recursion for `F_i^{(l)}`; the proof shows `(C + βG)ⁱ = D_i + Σ_{l=1}^i βˡ F_i^{(l)}`. | [`OneParamD.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/OneParamD.lean), [`OneParamF.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/OneParamF.lean), [`OneParamPowEq.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/OneParamPowEq.lean), [`OneParamSumPowEq.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/OneParamSumPowEq.lean), [`OfOneParamPoly.lean`](../../src/CORALean/ContSet/Zonotope/Real/Operations/OfOneParamPoly.lean), [`OfOneParamPolyContains.lean`](../../src/CORALean/ContSet/Zonotope/Real/Theorems/OfOneParamPolyContains.lean), [`ExpmOneParam.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpmOneParam.lean), [`ExpTaylorMemExpmOneParam.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpTaylorMemExpmOneParam.lean), [`ExpMemExpmOneParam.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpMemExpmOneParam.lean), in floats [`ExpmOneParamFloat.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/ExpmOneParamFloat.lean), [`ExpmOneParamFloatOuter.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/ExpmOneParamFloatOuter.lean) — the recursion and `K(r)` as printed, the power identity, the Taylor polynomial in `K(r)` for every `β`, and the theorem with `E(r)` the remainder of `Eq. 3`. **As printed:** "tightly" is the paper's adjective for the construction, which folds the even powers into the center and halves their generators ("tightening the result", in the proof), and `K(r)` is built that way here; the paper states no tightness measure or criterion, so the inclusion `{e^{Ar}} ⊆ K(r) ⊕ E(r)` is what the statement asserts. | `correct` |
| `Sec. IV-B` | The partial input solution `x_{i,c}(r) = Σ_{i=0}^η Aⁱ(β) c(β) r^{i+1}/(i+1)! ⊕ ∫ E(r) dt c(β)`, `∫ E(r) dt ⊆ E(r) r` ([25]); `Aⁱ(β) c(β) = (C + βG)ⁱ(c_c + β g_c)` "can be computed similarly, as shown in the proof of Theorem 1, yielding a similar result enclosed by a zonotope". | [`OneParamSumPowEq.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/OneParamSumPowEq.lean), [`InputOneParam.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Operations/InputOneParam.lean), [`InputOneParamContains.lean`](../../src/CORALean/ContDynamics/LinearSys/MatExp/Theorems/InputOneParamContains.lean) — the Taylor part, done as Thm. 1's proof does it: for every `β`, the polynomial lies in the zonotope of its coefficients with the even powers halved; the remainder bound `∫ E(r) dt ⊆ E(r) r` is the thesis's (`Thm. 3.1` there) | `correct` |
| `Sec. V` | Falsification by rapidly-exploring random trees: per time interval, sample states, extend the nearest (in the normalized distance `‖N(x_s - x^{(i)})‖₂`) by the best of the input set's vertices, and check the reached states against the low-order model's reachable set, enlarged until `P ẋ ∈ f(x̃, w, u, p) ⊕ V`. | n/a — randomized falsification, which CORALean does not cover (CORA's `conform`/`isconform` with `'RRT'`) | `not-covered` |
| `Sec. VI-A` | The tested maneuvers: references from accelerations within Kamm's circle, jerk-limited (Table III). | n/a — experimental setup | `not-a-claim` |
| `Sec. VI-B` | The disturbance needed to enclose all RRT states, with and without uncertain friction; computation times (Table IV); Fig. 5. | n/a — experiments | `not-a-claim` |
| `Table I` | The bicycle model's parameters. | n/a — model data | `not-a-claim` |
| `Table II` | The high-order model's initial values. | n/a — model data | `not-a-claim` |
