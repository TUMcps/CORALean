module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalInvNatFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalTaylorSeriesFloat

@[expose] public section

/-!
# The noise covariance of a step and the flow, in floats

CORA.cpp's `noise_covariance`: the exponential of `[-A C Cᵀ; 0 Aᵀ] r / 2ᵏ` as an interval matrix.
Its last block is `e^{Aᵀh}` with `h = r / 2ᵏ`, the block above it `e^{-Ah} Σ_s(h)`. The covariance
and the flow are then doubled `k` times: `Σ_s(2h) = Σ_s(h) + e^{Ah} Σ_s(h) e^{Aᵀh}`.

## Inputs
* `A` – system matrix
* `C` – noise matrix
* `r` – step
* `k` – number of halvings
* `η` – order of the series

## Output
* enclosures of the covariance and of `e^{Ar}`, or none where the series does not converge
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box of the matrix `[-A C Cᵀ; 0 Aᵀ]`. -/
@[step_of LinProbSys.noiseCovarianceFloat]
def LinProbSys.step_noiseBlocks (A : Mat 𝕋 n n) (C : Mat 𝕋 n m) :
    Interval (Mat 𝕋 (n + n) (n + n)) :=
  let Q := (Interval.matMul (Interval.point C) (Interval.point C.transpose)).materialiseMat
  let block := fun Q' : Mat 𝕋 n n => fun i j =>
    Fin.addCases (fun a => Fin.addCases (fun b => (-A) a b) (fun b => Q' a b) j)
      (fun a => Fin.addCases (fun _ => zero) (fun b => A b a) j) i
  ⟨block Q.inf, block Q.sup⟩

/-- `k` doublings of the covariance `N` and the flow `F` of a time. -/
@[step_of LinProbSys.noiseCovarianceFloat]
def LinProbSys.step_noiseDoubling : ℕ → Interval (Mat 𝕋 n n) → Interval (Mat 𝕋 n n) →
    Interval (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)
  | 0, N, F => (N, F)
  | k + 1, N, F =>
    let FN := (Interval.matMul F N).materialiseMat
    let moved := (Interval.matMul FN ⟨F.inf.transpose, F.sup.transpose⟩).materialiseMat
    LinProbSys.step_noiseDoubling k (Interval.matPlus N moved).materialiseMat
      (Interval.matMul F F).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes of `Σ_s(r)` and of `e^{Ar}`. -/
def LinProbSys.noiseCovarianceFloat (A : Mat 𝕋 n n) (C : Mat 𝕋 n m) (r : 𝕋) (k η : ℕ) :
    Option (Interval (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)) :=
  -- 1. the matrix over the time `r / 2ᵏ`
  if !ltStrict zero (nsmulDown (2 ^ k) (one : 𝕋)) then none else
  let M := (Interval.smul r r (LinProbSys.step_noiseBlocks A C)).materialiseMat
  -- 2. its exponential
  (MatExp.expIntervalTaylorSeries (MatExp.invNatSmul (2 ^ k) M).materialiseMat η).map fun E₀ =>
    let E := E₀.materialiseMat
    -- 3. the flow from the last block, the covariance from it and the block above
    let F : Interval (Mat 𝕋 n n) := ⟨fun i j => E.inf (Fin.natAdd n j) (Fin.natAdd n i),
      fun i j => E.sup (Fin.natAdd n j) (Fin.natAdd n i)⟩
    let G : Interval (Mat 𝕋 n n) := ⟨fun i j => E.inf (Fin.castAdd n i) (Fin.natAdd n j),
      fun i j => E.sup (Fin.castAdd n i) (Fin.natAdd n j)⟩
    -- 4. both doubled `k` times
    LinProbSys.step_noiseDoubling k (Interval.matMul F G).materialiseMat F

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
