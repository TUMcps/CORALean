module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard

@[expose] public section

/-!
# CORA.cpp's steps of `standard` with an input, in floats

CORA.cpp's `StandardSteps` (CORA's `priv_reach_standard.m` [1]), every operation in its order, so
that a run at the round-to-nearest scalar is CORA.cpp's bit for bit. The time-point set `X` is
mapped once, `Htp = e^{AΔt} X + P^u` and `Hti = conv(X, Htp) + F X + C_input` give the first step;
later steps map both affine solutions and add the constant input again, reduced to the order `ρ`;
the time-varying solution `PU` accumulates the images `e^{AΔt} PU`. A step is `R_k = Hti + PU` with
the time-point set `Htp + PU`. CORA adds the curvature `C_input` of the constant input to every
step unmapped, which loses states (`LinearSys.standardRtiCora_counterexample`).
The matrices and the input solution of one step are inputs, not computed here.

## Inputs
* `X0` – initial set
* `eAdt` – the matrix exponential `e^{AΔt}`
* `F` – the correction matrix
* `inp` – the input solution of one step `(PU, Pu, Cinput)`, none for no input
* `ρ` – the order that bounds the sets
* `k` – the number of steps

## Output
* per step the set over the step and the set at its end

## References

* [1] [A. Girard. "Reachability of Uncertain Linear Systems Using Zonotopes". Hybrid Systems:
      Computation and Control,
      2005.](../../../../../references/2005/girard-hscc-reachability-zonotopes.md)
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

namespace LinearSys

/-- The identity matrix. -/
@[step_of LinearSys.standardStepsFloat]
def step_eyeFloat : Mat 𝕋 n n := fun i j => if i = j then one else zero

/-- The affine solutions of the first step: `Htp = e^{AΔt} X + P^u`,
`Hti = conv(X, Htp) + F X + C_input`; the later steps map the curvature `C_input` with it. -/
@[step_of LinearSys.standardStepsFloat]
def step_firstFloat (X : Zonotope (Vec 𝕋 n)) (eAdt : Mat 𝕋 n n) (F : Interval (Mat 𝕋 n n))
    (Pu : Vec 𝕋 n) (Cinput : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  let Htp := Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt X) (Zonotope.point Pu)
  (Htp, Plus.plus (Plus.plus (LinComb.linComb X Htp)
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F X)) Cinput)

/-- A later step: both affine solutions mapped and shifted, the image of the input solution of
one step more, the sums reduced to the order `ρ`. The state is `(Htp, Hti, PUnext, PU)`. -/
@[step_of LinearSys.standardStepsFloat]
def step_laterFloat (eAdt : Mat 𝕋 n n) (Pu : Vec 𝕋 n) (ρ : ℕ)
    (s : Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) :=
  let shift (H : Zonotope (Vec 𝕋 n)) := Zonotope.reduceGirard
    (Plus.plus (Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt H) (Zonotope.point Pu)) ρ
  let PUnext := Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt s.2.2.1
  (shift s.1, shift s.2.1, PUnext, Zonotope.reduceGirard (Plus.plus s.2.2.2 PUnext) ρ)

/-- The `k` steps from the state `(Htp, Hti, PUnext, PU)` of the first: the set over the step and
the set at its end. -/
@[step_of LinearSys.standardStepsFloat]
def step_runFloat (eAdt : Mat 𝕋 n n) (Pu : Vec 𝕋 n) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n) →
    List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | 0, _ => []
  | m + 1, s =>
    (Plus.plus s.2.1 s.2.2.2, Plus.plus s.1 s.2.2.2) ::
      step_runFloat eAdt Pu ρ m (step_laterFloat eAdt Pu ρ s)

/-- The steps without an input: `X` mapped, the enclosure of `X` and its image plus `F X`. -/
@[step_of LinearSys.standardStepsFloat]
def step_runPlainFloat (eAdt : Mat 𝕋 n n) (F : Interval (Mat 𝕋 n n)) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))
  | 0, _ => []
  | m + 1, X =>
    let Xnext := Mtimes.mtimes (ContSet := 𝒵[𝕋]) eAdt X
    (Plus.plus (LinComb.linComb X Xnext) (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) F X),
      Xnext) :: step_runPlainFloat eAdt F m Xnext

end LinearSys


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets over the `k` steps and at their ends, from `X0` mapped by `e^{AΔt}` per step. -/
def LinearSys.standardStepsFloat (X0 : Zonotope (Vec 𝕋 n)) (eAdt : Mat 𝕋 n n)
    (F : Interval (Mat 𝕋 n n))
    (inp : Option (Zonotope (Vec 𝕋 n) × Vec 𝕋 n × Zonotope (Vec 𝕋 n))) (ρ k : ℕ) :
    List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) :=
  let X := Mtimes.mtimes (ContSet := 𝒵[𝕋]) (LinearSys.step_eyeFloat (𝕋 := 𝕋)) X0
  match inp with
  | none => LinearSys.step_runPlainFloat eAdt F k X
  | some (PU, Pu, Cinput) =>
    let H := LinearSys.step_firstFloat X eAdt F Pu Cinput
    LinearSys.step_runFloat eAdt Pu ρ k (H.1, H.2, PU, PU)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
