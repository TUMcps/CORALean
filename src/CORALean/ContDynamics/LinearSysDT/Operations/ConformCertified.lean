module

public import CORALean.ContDynamics.LinearSysDT.LinearSysDT
public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.Global.Float.Interfaces
public import CORALean.Global.StepOf
public import CORALean.Global.LinProg.Certify.Operations.RepairFactors

@[expose] public section

/-!
# A run that explains a measured output, by its factors

CORA.cpp's `isconform` while its programs are checked: whether factors of the initial set, the
inputs, the disturbances and the noise up to step `k` give a run whose output is the measured one.
The run is computed over the rationals, so nothing rounds. The solver's factors are only a hint:
they are tried as they are, then moved onto the measured output, those near a face of the unit box
on it.

The factors stand one after the other: those of `X₀`, then for every step those of `U`, `W` and `V`.

## Inputs
* `sys` – system
* `X₀` – initial set, about the initial state of the test case
* `U` – input set, about the inputs of the test case
* `W` – disturbance set
* `V` – noise set
* `tol` – how far each output may miss the measured one
* `x0` – initial state of the test case
* `u` – inputs of the test case
* `k` – step
* `y` – measured outputs at that step, none where nothing was measured
* `hint` – factors of the sets that the solver found, none if it found none

## Output
* whether the factors, or those next to them, prove the measurement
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

/-- The point of a set at the factors `a s, a (s + 1), …`. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_point {d : ℕ} (Z : Zonotope (Vec 𝕋 d)) (a : Array ℚ) (s : ℕ) : Vector ℚ d :=
  Vector.ofFn fun i =>
    ToRat.toRat (Z.c i) + ∑ j : Fin Z.h, ToRat.toRat (Z.G j i) * a.getD (s + j) 0

/-- The image of a vector. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_image {d e : ℕ} (M : Mat 𝕋 d e) (v : Vector ℚ e) : Vector ℚ d :=
  Vector.ofFn fun i => ∑ j : Fin e, ToRat.toRat (M i j) * v[j]

/-- The point of a set at the factors, moved by a stored vector. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_about {d : ℕ} (z : Vec 𝕋 d) (Z : Zonotope (Vec 𝕋 d)) (a : Array ℚ) (s : ℕ) :
    Vector ℚ d :=
  let p := step_point Z a s
  Vector.ofFn fun i => ToRat.toRat (z i) + p[i]

/-- Where the factors of step `j` begin. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_start (sys : LinearSysDT 𝕋 n) (X₀ : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 sys.m)) (W : Zonotope (Vec 𝕋 sys.r)) (V : Zonotope (Vec 𝕋 sys.s))
    (j : ℕ) : ℕ :=
  X₀.h + j * (U.h + W.h + V.h)

/-- The state of the run at each step. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_state (sys : LinearSysDT 𝕋 n) (X₀ : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 sys.m)) (W : Zonotope (Vec 𝕋 sys.r)) (V : Zonotope (Vec 𝕋 sys.s))
    (x0 : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m) (a : Array ℚ) : ℕ → Vector ℚ n
  | 0 => step_about x0 X₀ a 0
  | j + 1 =>
    let s := sys.step_start X₀ U W V j
    let Ax := step_image sys.A (sys.step_state X₀ U W V x0 u a j)
    let Bv := step_image sys.B (step_about (u j) U a s)
    let Ew := step_image sys.E (step_point W a (s + U.h))
    Vector.ofFn fun i => Ax[i] + Bv[i] + ToRat.toRat (sys.c i) + Ew[i]

/-- The output of the run at step `k`. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_output (sys : LinearSysDT 𝕋 n) (X₀ : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 sys.m)) (W : Zonotope (Vec 𝕋 sys.r)) (V : Zonotope (Vec 𝕋 sys.s))
    (x0 : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m) (k : ℕ) (a : Array ℚ) : Vector ℚ sys.q :=
  let s := sys.step_start X₀ U W V k
  let Cx := step_image sys.C (sys.step_state X₀ U W V x0 u a k)
  let Dv := step_image sys.D (step_about (u k) U a s)
  let Fz := step_image sys.F (step_point V a (s + U.h + W.h))
  Vector.ofFn fun i => Cx[i] + Dv[i] + ToRat.toRat (sys.k i) + Fz[i]

/-- Whether the factors are in the unit box and their output is the measured one up to `tol`. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_explains {q : ℕ} (tol : 𝕋) (y : Fin q → Option 𝕋) (out : Vector ℚ q)
    (a : Array ℚ) : Bool :=
  (a.all fun v => (|v| ≤ 1 : Bool)) && (List.finRange q).all fun i =>
    (y i).all fun t => (|out[i] - ToRat.toRat t| ≤ ToRat.toRat tol : Bool)

/-- The equations of the factors for the measured outputs: the slopes, read off the runs of one
factor each, and what the run without factors misses. -/
@[step_of LinearSysDT.conformCertified]
def LinearSysDT.step_equations {q : ℕ} (output : Array ℚ → Vector ℚ q) (y : Fin q → Option 𝕋)
    (size : ℕ) : Array (Array ℚ) × Array ℚ :=
  let base := output #[]
  let columns := (Array.range size).map fun j =>
    output ((Array.range size).map fun i => if i = j then 1 else 0)
  let rows := (List.finRange q).filterMap fun i => (y i).map fun t =>
    (columns.map fun col => col[i] - base[i], ToRat.toRat t - base[i])
  ((rows.map (·.1)).toArray, (rows.map (·.2)).toArray)


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSysDT.conformCertified (sys : LinearSysDT 𝕋 n) (X₀ : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 sys.m)) (W : Zonotope (Vec 𝕋 sys.r)) (V : Zonotope (Vec 𝕋 sys.s))
    (tol : 𝕋) (x0 : Vec 𝕋 n) (u : ℕ → Vec 𝕋 sys.m) (k : ℕ) (y : Fin sys.q → Option 𝕋)
    (hint : Option (Array ℚ)) : Bool :=
  let output := sys.step_output X₀ U W V x0 u k
  hint.any fun a =>
    -- the factors as they are, else moved onto the equations
    step_explains tol y (output a) a ||
      let (M, t) := step_equations output y a.size
      [0, (1 : ℚ) / 2 ^ 40].any fun noise =>
        let b := repairFactors M t noise a
        step_explains tol y (output b) b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
