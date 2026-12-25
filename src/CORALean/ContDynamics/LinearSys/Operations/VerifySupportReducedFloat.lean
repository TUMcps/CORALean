module

public import CORALean.ContDynamics.LinearSys.Operations.OutputStates
public import CORALean.ContDynamics.LinearSys.Operations.VerifySupportFuncFloat

@[expose] public section

/-!
# `LinearSys.verifySupportReducedFloat`, the verification on the states that the outputs see

`LinearSys.verifySupportFuncFloat` for the system with the states of `LinearSys.outputStates` alone.
The rows of the outputs are the same, and a state that no output sees no longer enters the error
bounds: with `A = diag(-1, g)` and the row `x₁` the growth of `x₂` spoiled a verdict from `g = 58`.
If the outputs see every state, the run is that of the whole system, bit for bit.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `Cs` – float rows of the halfspaces in the output
* `Cm` – float output matrix
* `d` – float offsets of the halfspaces
* `tFinal` – float time horizon
* `minStep` – float smallest step size
* `fuel` – largest number of passes
* `cands` – rates to try for the growth bound, each with a weight of all states or none
* `steps` – number of steps of the first pass
* `shrink` – factor of the step size from pass to pass
* `window` – per row the closed time window it is required in; default: `[0, t_f]`

## Output
* the verdict and the statistics of the run
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m p r q k : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows `f` and the columns `g` of a matrix, stored. -/
@[step_of LinearSys.verifySupportReducedFloat]
def LinearSys.step_selectMat {a b a' b' : ℕ} (M : Mat 𝕋 a b) (f : Fin a' → Fin a)
    (g : Fin b' → Fin b) : Interval (Mat 𝕋 a' b') :=
  (Interval.point fun i j => M (f i) (g j)).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states that the rows see, the system of these states, and its verification. -/
def LinearSys.verifySupportReducedFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n) (G : Mat 𝕋 n m)
    (Bm : Mat 𝕋 n q) (uc : Vec 𝕋 q) (GU : Mat 𝕋 q k) (Cs : Mat 𝕋 r p) (Cm : Mat 𝕋 p n)
    (d : Vec 𝕋 r) (tFinal minStep : 𝕋) (fuel : ℕ)
    (cands : List (𝕋 × Option (Mat 𝕋 n n)) := []) (steps : ℕ := 128)
    (shrink : 𝕋 := half (half one))
    (window : Fin r → ℚ × ℚ := fun _ => (0, ToRat.toRat tFinal)) :
    LinearSys.VerifySupportResult 𝕋 r (LinearSys.outputStates A Cs Cm).toArray.size :=
  -- 1. the states
  let S := (LinearSys.outputStates A Cs Cm).toArray
  let f : Fin S.size → Fin n := fun i => S[i]
  -- 2. their system, with the weights of the candidates cut to them
  let A' := (LinearSys.step_selectMat A f f).sup
  let c' := (Interval.point fun i => c (f i)).materialise.sup
  let G' := (LinearSys.step_selectMat G f id).sup
  let B' := (LinearSys.step_selectMat Bm f id).sup
  let C' := (LinearSys.step_selectMat Cm id f).sup
  let cands' := cands.map fun x => (x.1, x.2.map fun P => (LinearSys.step_selectMat P f f).sup)
  -- 3. the verification
  LinearSys.verifySupportFuncFloat A' c' G' B' uc GU Cs C' d tFinal minStep fuel cands' steps shrink
    window

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
