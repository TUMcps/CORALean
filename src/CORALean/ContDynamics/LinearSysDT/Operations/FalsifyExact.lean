module

public import CORALean.ContDynamics.LinearSysDT.LinearSysDT
public import CORALean.Global.LinProg.Certify.Operations.RefutesBox
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The certificate of a falsified run of a linear discrete-time system

CORA.cpp's `falsify` finds a start state and an input per step by linear programs and a simulation.
Here the run is computed over the rationals, so nothing rounds, and its output at step `k` must
violate the specification. The system has no disturbance and no noise.

## Inputs
* `sys` – system
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `u` – input of every step
* `k` – the step

## Output
* whether the run violates the specification at step `k`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `M x + N u + c` over the rationals. -/
@[step_of LinearSysDT.falsifyExact]
def LinearSysDT.step_affine {d m : ℕ} (M : Mat 𝕋 d n) (N : Mat 𝕋 d m) (c : Vec 𝕋 d)
    (x : Vector ℚ n) (u : Vec 𝕋 m) : Vector ℚ d :=
  Vector.ofFn fun i => ∑ j : Fin n, ToRat.toRat (M i j) * x[j] +
    ∑ j, ToRat.toRat (N i j) * ToRat.toRat (u j) + ToRat.toRat (c i)

/-- The state after `k` steps. -/
@[step_of LinearSysDT.falsifyExact]
def LinearSysDT.step_exactState (sys : LinearSysDT 𝕋 n) (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m) :
    ℕ → Vector ℚ n
  | 0 => Vector.ofFn fun i => ToRat.toRat (x₀ i)
  | k + 1 => step_affine sys.A sys.B sys.c (sys.step_exactState x₀ u k) (u k)


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSysDT.falsifyExact (sys : LinearSysDT 𝕋 n) (H : HalfspaceRows 𝕋) (isUnsafe : Bool)
    (x₀ : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m) (k : ℕ) : Bool :=
  let y := step_affine sys.C sys.D sys.k (sys.step_exactState x₀ u k) (u k)
  H.refutesBox isUnsafe (fun i : Fin sys.q => y[i]) fun i => y[i]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
