module

public import CORALean.ContDynamics.LinearARX.LinearARX
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearARX.simulateFloat`

CORA's `linearARX/simulate` in directed rounding, in CORA.cpp's order: the window of the last `p`
outputs, the oldest first, times the matrices of the lags side by side, plus the window of the last
`p + 1` inputs times theirs. `simulateBox` runs the converted state-space system.

## Inputs
* `sys` – ARX system
* `y₀` – first `p` outputs
* `u` – input signal
* `k` – time point

## Output
* box of the output
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The matrices of the lags side by side, the oldest lag first: `[M_{p-1} … M_0]`. -/
@[step_of LinearARX.simulateFloat]
def LinearARX.step_lagRow {α : Type} (M : Fin p → Matrix (Fin q) (Fin m) α) :
    Matrix (Fin q) (Fin (p * m)) α :=
  fun i s => M (Fin.rev (finProdFinEquiv.symm s).1) i (finProdFinEquiv.symm s).2

/-- `p` signals from `k` on as one vector, the oldest first. -/
@[step_of LinearARX.simulateFloat]
def LinearARX.step_window {α : Type} (p : ℕ) (u : ℕ → Fin m → α) (k : ℕ) : Fin (p * m) → α :=
  fun s => u (k + (finProdFinEquiv.symm s).1) (finProdFinEquiv.symm s).2

/-- The output after the window `W` of the last `p` outputs, which starts at `k`: the row of the
lags times the window plus the row of the inputs times `u(k), …, u(k+p)`. -/
@[step_of LinearARX.simulateFloat]
def LinearARX.step_nextFloat (sys : LinearARX 𝕋 q m p) (u : ℕ → Vec 𝕋 m) (k : ℕ)
    (W : Interval (Vec 𝕋 (p * q))) : Interval (Vec 𝕋 q) :=
  ((Interval.mtimes (LinearARX.step_lagRow sys.Abar) W).plus
    (Interval.mtimes (LinearARX.step_lagRow sys.Bbar)
      (Interval.point (LinearARX.step_window (p + 1) u k)))).materialise

/-- The window of the outputs `y(k), …, y(k+p-1)`: the one before without its oldest output, the
next output appended. -/
@[step_of LinearARX.simulateFloat]
def LinearARX.step_windowFloat (sys : LinearARX 𝕋 q m p) (y₀ : Vec 𝕋 (p * q)) (u : ℕ → Vec 𝕋 m) :
    ℕ → Interval (Vec 𝕋 (p * q))
  | 0 => Interval.point y₀
  | k + 1 =>
    let W := sys.step_windowFloat y₀ u k
    let y := sys.step_nextFloat u k W
    (⟨fun s => if h : (finProdFinEquiv.symm s).1.val + 1 < p then
          W.inf (finProdFinEquiv (⟨_, h⟩, (finProdFinEquiv.symm s).2))
        else y.inf (finProdFinEquiv.symm s).2,
      fun s => if h : (finProdFinEquiv.symm s).1.val + 1 < p then
          W.sup (finProdFinEquiv (⟨_, h⟩, (finProdFinEquiv.symm s).2))
        else y.sup (finProdFinEquiv.symm s).2⟩ : Interval (Vec 𝕋 (p * q))).materialise


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of the output `y(k)` of the run from the first `p` outputs `y₀`. -/
def LinearARX.simulateFloat (sys : LinearARX 𝕋 q m p) (y₀ : Vec 𝕋 (p * q)) (u : ℕ → Vec 𝕋 m)
    (k : ℕ) : Interval (Vec 𝕋 q) :=
  if h : k < p then Interval.point fun b => y₀ (finProdFinEquiv (⟨k, h⟩, b))
  else sys.step_nextFloat u (k - p) (sys.step_windowFloat y₀ u (k - p))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
