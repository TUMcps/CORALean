module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut
public import CORALean.ContSet.Zonotope.Float.Operations.RepresentsaOrigin

@[expose] public section

/-!
# CORA.cpp's one step on one block, in floats

CORA.cpp's `priv_one_step` (CORA's `priv_reach_standard.m` [1]) of the one block that spans the
state, every operation in its order, so that a run at the round-to-nearest scalar is CORA.cpp's
bit for bit: the time-varying input solution as the terms of the series kept apart, the constant
input's solution in closed form where `A` is invertible and as the series otherwise, the hull
with the origin and the curvature of the input, the homogeneous solution and the sums of the
step. The matrix exponential, the inverse, the powers of `A` with their weights and the remainder
and correction matrices are inputs, not computed here.

## Inputs
* `X` – state set
* `U` – input set
* `u` – constant input
* `Δt` – step size
* `eAdt` – the matrix exponential `e^{AΔt}`
* `Ainv` – the inverse of `A`, none if it is singular
* `terms` – the powers `Aⁱ` with their weights `Δtⁱ⁺¹/(i+1)!`, `i = 1` to the Taylor order
* `rem` – the remainder of the exponential series
* `F` – the correction matrix of the state
* `G` – the correction matrix of the input

## Output
* the sets of the step: at its end, over it, the homogeneous ones, the input solutions and the
  curvatures

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSys

/-- The matrix scaled entry by entry. -/
@[step_of LinearSys.blockStepFloat]
def step_scaleFloat (M : Mat 𝕋 n n) (s : 𝕋) : Mat 𝕋 n n := fun i j => mulUp (M i j) s

/-- The identity matrix scaled by `Δt`. -/
@[step_of LinearSys.blockStepFloat]
def step_identityScaledFloat (Δt : 𝕋) : Mat 𝕋 n n := fun i j =>
  mulUp (if i = j then one else zero) Δt

/-- The sum of two matrices. -/
@[step_of LinearSys.blockStepFloat]
def step_matAddFloat (A B : Mat 𝕋 n n) : Mat 𝕋 n n := fun i j => addUp (A i j) (B i j)

/-- `A - I`. -/
@[step_of LinearSys.blockStepFloat]
def step_minusIdentityFloat (A : Mat 𝕋 n n) : Mat 𝕋 n n := fun i j =>
  subDown (A i j) (if i = j then one else zero)

/-- The matrix product, each entry summed from the last term: `a₀b₀ + (a₁b₁ + (… + 0))`. -/
@[step_of LinearSys.blockStepFloat]
def step_productFloat (A B : Mat 𝕋 n n) : Mat 𝕋 n n := fun i j =>
  (List.finRange n).foldr (fun q acc => addUp (mulUp (A i q) (B q j)) acc) zero

/-- The interval matrix scaled by the non-negative `Δt`. -/
@[step_of LinearSys.blockStepFloat]
def step_scaleIntervalFloat (I : Interval (Mat 𝕋 n n)) (Δt : 𝕋) : Interval (Mat 𝕋 n n) :=
  ⟨fun i j => mulDown (I.inf i j) Δt, fun i j => mulUp (I.sup i j) Δt⟩

/-- The series `Δt I + Σ Aⁱ Δtⁱ⁺¹/(i+1)!`, the terms added from the first. -/
@[step_of LinearSys.blockStepFloat]
def step_seriesFloat (Δt : 𝕋) (terms : List (Mat 𝕋 n n × 𝕋)) : Mat 𝕋 n n :=
  terms.foldl (fun acc t => step_matAddFloat acc (step_scaleFloat t.1 t.2))
    (step_identityScaledFloat Δt)

/-- The time-varying solution of the input set: `Δt U`, the terms of the series one by one, and
the remainder. -/
@[step_of LinearSys.blockStepFloat]
def step_timeVaryingFloat (U : Zonotope (Vec 𝕋 n)) (Δt : 𝕋) (terms : List (Mat 𝕋 n n × 𝕋))
    (rem : Interval (Mat 𝕋 n n)) : Zonotope (Vec 𝕋 n) :=
  if U.representsa_origin then Zonotope.origin n else
  let P := terms.foldl
    (fun P t => Plus.plus P (Mtimes.mtimes (ContSet := 𝒵[𝕋]) (step_scaleFloat t.1 t.2) U))
    (Mtimes.mtimes (ContSet := 𝒵[𝕋]) (step_identityScaledFloat Δt) U)
  Plus.plus P (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) (step_scaleIntervalFloat rem Δt) U)

/-- The constant input's solutions: at the end of the step, its curvature, and over the step. -/
@[step_of LinearSys.blockStepFloat]
def step_constantFloat (u : Zonotope (Vec 𝕋 n)) (Δt : 𝕋) (eAdt : Mat 𝕋 n n)
    (Ainv : Option (Mat 𝕋 n n)) (terms : List (Mat 𝕋 n n × 𝕋)) (rem : Interval (Mat 𝕋 n n))
    (G : Interval (Mat 𝕋 n n)) : Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  if u.representsa_origin then
    (Zonotope.origin n, Zonotope.origin n, Zonotope.origin n) else
  -- the end of the step: a closed form for an invertible matrix, else the series and its remainder
  let Ptp := match Ainv with
    | some Ai => Mtimes.mtimes (ContSet := 𝒵[𝕋])
        (step_productFloat Ai (step_minusIdentityFloat eAdt)) u
    | none => Plus.plus
        (Mtimes.mtimes (ContSet := 𝒵[𝕋]) (step_seriesFloat Δt terms) u)
        (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) (step_scaleIntervalFloat rem Δt) u)
  let Cin := Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) G u
  (Ptp, Cin, Plus.plus (Zonotope.encloseCut Ptp (Zonotope.origin n)) Cin)

end LinearSys


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets of the step: at its end, over it, the homogeneous ones at its end and over it, the
time-varying and the constant solution, the curvature of the state and of the input. -/
def LinearSys.blockStepFloat (X U u : Zonotope (Vec 𝕋 n)) (Δt : 𝕋) (eAdt : Mat 𝕋 n n)
    (Ainv : Option (Mat 𝕋 n n)) (terms : List (Mat 𝕋 n n × 𝕋)) (rem F G : Interval (Mat 𝕋 n n)) :
    List (Zonotope (Vec 𝕋 n)) :=
  let PU := LinearSys.step_timeVaryingFloat U Δt terms rem
  let Pu := LinearSys.step_constantFloat u Δt eAdt Ainv terms rem G
  -- the homogeneous solution, the constant input shifts the end of the step
  let curvature := Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F X
  let Htp := Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt X) Pu.1
  let Hti := Plus.plus (Zonotope.encloseCut X Htp) curvature
  [ Plus.plus Htp PU, Plus.plus Hti (Plus.plus PU Pu.2.1), Htp, Hti, PU, Pu.1, curvature, Pu.2.1 ]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
