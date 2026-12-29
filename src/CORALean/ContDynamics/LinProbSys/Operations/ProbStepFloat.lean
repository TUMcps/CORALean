module

public import CORALean.ContDynamics.LinProbSys.Operations.NoiseCovarianceFloat
public import CORALean.ContDynamics.LinearSys.Operations.ReachStandardSoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoToZonotope
public import CORALean.ContSet.Interval.Float.Operations.LoewnerUpper
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Operations.Plus
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceGirard

@[expose] public section

/-!
# One step of the laws of a linear system with white noise, in floats

CORA.cpp's step of `linProbSys/initReach` and `post`, where CORA's covariance is that of the drift
`-A`. The means take one step of the proven linear reach. A covariance is a matrix above the exact
one (`Interval.loewnerUpper`): at the end `F S Fᵀ + Σ_s(r)`, over the step `S + Σ_s(r)`. Within
the step the flow moves a point `z` of the confidence set by `(e^{At} - 1) z`, the solution of `y'
= A y + A z` from `0`; the means over the step grow by these moves, `z` in the box of the
confidence set.

## Inputs
* `A` – system matrix
* `Bm` – input matrix
* `C` – noise matrix
* `c` – center of the means
* `G` – generators of the means
* `S` – covariance at the start
* `γ` – size of the confidence sets
* `uc` – center of the inputs
* `GU` – generators of the inputs
* `cert` – Lyapunov certificate, if any
* `speed` – choice of the curvature of the means
* `r` – step
* `ρ` – zonotope order
* `k` – number of halvings of the noise
* `η` – order of the series of the noise
* `p` – precision of the roots

## Output
* means and covariance over the step and at its end, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m mG mU q : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sets over one step of the linear reach and at its end. -/
@[step_of LinProbSys.probStepFloat]
def LinProbSys.step_linearStep (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n mG) (Bm : Mat 𝕋 n mU)
    (uc : Vec 𝕋 mU) (GU : Mat 𝕋 mU q) (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋))
    (speed : Bool) (r : 𝕋) (ρ : ℕ) : Option (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)) := do
  let sets ← LinearSys.reachStandardSoundFloat A c G Bm uc GU
    (fun i j => if i = j then one else zero) cert speed r ρ 1
  let R ← sets.head?
  pure (R.1.zonotope.absorbRoundingIfAny.materialise, R.2.zonotope.absorbRoundingIfAny.materialise)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The means and the covariance over a step from the laws `(⟨c, G⟩, S)`, and at its end. -/
def LinProbSys.probStepFloat (A : Mat 𝕋 n n) (Bm : Mat 𝕋 n mU) (C : Mat 𝕋 n m) (c : Vec 𝕋 n)
    (G : Mat 𝕋 n mG) (S : Mat 𝕋 n n) (γ : 𝕋) (uc : Vec 𝕋 mU) (GU : Mat 𝕋 mU q)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (speed : Bool) (r : 𝕋) (ρ k η p : ℕ) :
    Option ((Zonotope (Vec 𝕋 n) × Mat 𝕋 n n) × (Zonotope (Vec 𝕋 n) × Mat 𝕋 n n)) := do
  -- 1. the means over the step and at its end
  let (over, last) ← LinProbSys.step_linearStep A c G Bm uc GU cert speed r ρ
  -- 2. the noise of the step and the flow
  let (N, F) ← LinProbSys.noiseCovarianceFloat A C r k η
  -- 3. the moves of the box of the confidence set
  let box : Vec 𝕋 n := fun i => mulUp γ (sqrtUp p (maximum zero (S i i)))
  let (moves, _) ← LinProbSys.step_linearStep A (fun _ => zero) (fun _ (j : Fin 0) => j.elim0) A
    (fun _ => zero) (diagonalBlock box) cert false r ρ
  -- 4. the laws over the step and at its end
  let FS := (Interval.matMul F (Interval.point S)).materialiseMat
  let moved := (Interval.matMul FS ⟨F.inf.transpose, F.sup.transpose⟩).materialiseMat
  pure (((over.plus moves).reduceGirard ρ,
      (Interval.matPlus (Interval.point S) N).materialiseMat.loewnerUpper),
    (last, (Interval.matPlus moved N).materialiseMat.loewnerUpper))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
