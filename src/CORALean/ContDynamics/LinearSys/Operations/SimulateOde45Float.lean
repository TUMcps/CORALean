module

public import CORALean.Global.Float.HalfPow
public import CORALean.Global.Float.RatUp
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinearSys.simulateOde45Float`, MATLAB's `ode45` on `x' = A x`

The Dormand-Prince pair of order 5 and 4 with MATLAB's step control at its default tolerances and
three interpolated points per step, as CORA.cpp computes it. The fifth roots of the step control
come from sixteen Newton steps from 1, which reach every root above 0.1; below, the control cuts
off. This is a simulation: no bound of its error is claimed. The zonotope verification takes only
its first error bound from it, and is sound for any (`LinearSys.verifyZonotopeRunFloat_sound`).

## Inputs
* `A` – float system matrix, a row each
* `x₀` – float initial state
* `tFinal` – horizon

## Output
* the times and the states, from `0` to `tFinal`; none if a million trials do not reach it
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `m / d`, for a negative `m` the negative of the nearest value of `-m / d`. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeRat (m : ℤ) (d : ℕ) : 𝕋 :=
  if m < 0 then neg (ratUp (m.natAbs / d)) else ratUp (m.natAbs / d)

/-- `std::max(a, b)`: `b` only if `a < b`, so that a NaN in `b` is passed over. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeMax (a b : 𝕋) : 𝕋 := if ltStrict a b then b else a

/-- The fifth root of `x` in `[0, 1]` by sixteen Newton steps `(4 r + x / r⁴) / 5` from 1. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeFifthRoot (x : 𝕋) : 𝕋 :=
  (fun r => divUp (addUp (mulUp (ratUp 4) r) (divUp x (mulUp (mulUp (mulUp r r) r) r)))
    (ratUp 5))^[16] one

/-- The stages of the Dormand-Prince pair, a row of coefficients each. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeStages : Array (Array 𝕋) :=
  let r := LinearSys.step_odeRat (𝕋 := 𝕋)
  #[#[r 1 5], #[r 3 40, r 9 40], #[r 44 45, r (-56) 15, r 32 9],
    #[r 19372 6561, r (-25360) 2187, r 64448 6561, r (-212) 729],
    #[r 9017 3168, r (-355) 33, r 46732 5247, r 49 176, r (-5103) 18656],
    #[r 35 384, zero, r 500 1113, r 125 192, r (-2187) 6784, r 11 84]]

/-- The difference of the two solutions, per stage. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeError : Array 𝕋 :=
  let r := LinearSys.step_odeRat (𝕋 := 𝕋)
  #[r 71 57600, zero, r (-71) 16695, r 71 1920, r (-17253) 339200, r 22 525, r (-1) 40]

/-- The weights of the dense output, per stage at `1/4`, `1/2` and `3/4` of the step. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeDense : Array (Array 𝕋) :=
  let r := LinearSys.step_odeRat (𝕋 := 𝕋)
  let coefficients : Array (Array 𝕋) :=
    #[#[one, r (-183) 64, r 37 12, r (-145) 128], #[zero, zero, zero, zero],
      #[zero, r 1500 371, r (-1000) 159, r 1000 371], #[zero, r (-125) 32, r 125 12, r (-375) 64],
      #[zero, r 9477 3392, r (-729) 106, r 25515 6784], #[zero, r (-11) 7, r 11 3, r (-55) 28],
      #[zero, r 3 2, r (-4) 1, r 5 2]]
  #[r 1 4, r 1 2, r 3 4].map fun s => coefficients.map fun b =>
    -- `b₀ s + b₁ s² + b₂ s³ + b₃ s⁴`
    let at' := fun i => b.getD i zero
    addUp (addUp (addUp (mulUp (at' 0) s) (mulUp (mulUp (at' 1) s) s))
      (mulUp (mulUp (mulUp (at' 2) s) s) s)) (mulUp (mulUp (mulUp (mulUp (at' 3) s) s) s) s)

/-- `y + Σ_q (h w_q) k_q`, stage by stage. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeCombine (y : Array 𝕋) (term : ℕ → ℕ → 𝕋) (stages : ℕ) : Array 𝕋 :=
  (List.range y.size).toArray.map fun i =>
    (List.range stages).foldl (fun s q => addUp s (term i q)) (y.getD i zero)

/-- The state of the simulation: the time and state reached, the derivative there, the size of the
next step, whether a trial of it failed, and the points so far. -/
@[step_of LinearSys.simulateOde45Float]
structure LinearSys.step_OdeState (𝕋 : Type) where
  t : 𝕋
  y : Array 𝕋
  slope : Array 𝕋
  size : 𝕋
  failed : Bool
  times : Array 𝕋
  states : Array (Array 𝕋)

/-- What does not change over the steps. -/
@[step_of LinearSys.simulateOde45Float]
structure LinearSys.step_OdeSetup (𝕋 : Type) where
  A : Array (Array 𝕋)
  tFinal : 𝕋
  rtol : 𝕋
  threshold : 𝕋
  stages : Array (Array 𝕋)
  error : Array 𝕋
  dense : Array (Array 𝕋)

/-- `A x`. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeSlope (A : Array (Array 𝕋)) (x : Array 𝕋) : Array 𝕋 :=
  A.map fun row => (List.range x.size).foldl (fun s j =>
    addUp s (mulUp (row.getD j zero) (x.getD j zero))) zero

/-- One trial: the step within its bounds and stretched to the end where it is near, the stages, the
error estimate, then a smaller step or the points of the step and the size of the next one. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeTrial (P : LinearSys.step_OdeSetup 𝕋) (S : LinearSys.step_OdeState 𝕋) :
    LinearSys.step_OdeState 𝕋 :=
  let rat := LinearSys.step_odeRat (𝕋 := 𝕋)
  let hmin := halfPow 48 S.t
  let hmax := mulUp (ratUp (3602879701896397 / 2 ^ 55)) P.tFinal
  let h := minimum hmax (maximum hmin S.size)
  let last := le (subUp P.tFinal S.t) (mulUp (ratUp (2476979795053773 / 2 ^ 51)) h)
  let h := if last then subUp P.tFinal S.t else h
  -- the stages; the last one is taken at the end of the step
  let (k, y') := P.stages.foldl (fun (k, _) a =>
    let y' := LinearSys.step_odeCombine S.y (fun i q =>
      mulUp (mulUp h (a.getD q zero)) ((k.getD q #[]).getD i zero)) a.size
    (k.push (LinearSys.step_odeSlope P.A y'), y')) (#[S.slope], S.y)
  -- the largest error estimate relative to the state
  let ε := (List.range S.y.size).foldl (fun ε i =>
    let d := (List.range 7).foldl (fun d s =>
      addUp d (mulUp ((k.getD s #[]).getD i zero) (P.error.getD s zero))) zero
    let w := LinearSys.step_odeMax (LinearSys.step_odeMax (absolute (S.y.getD i zero))
      (absolute (y'.getD i zero))) P.threshold
    LinearSys.step_odeMax ε (divUp (mulUp h (absolute d)) w)) zero
  if !le ε P.rtol && ltStrict hmin h then
    let shrink := if S.failed then half one else
      LinearSys.step_odeMax (ratUp (3602879701896397 / 2 ^ 55))
        (mulUp (ratUp (3602879701896397 / 2 ^ 52)) (LinearSys.step_odeFifthRoot (divUp P.rtol ε)))
    { S with size := mulUp shrink h, failed := true }
  else
    -- the end of the step, the size of the next one, and the points within
    let t' := if last then P.tFinal else addUp S.t h
    let grow := mulUp (rat 5 4) (LinearSys.step_odeFifthRoot (divUp ε P.rtol))
    let size := if S.failed then h
      else if ltStrict (ratUp (3602879701896397 / 2 ^ 54)) grow then divUp h grow
      else mulUp (ratUp 5) h
    { t := t', y := y', slope := k.getD 6 #[], size, failed := false,
      times := S.times ++ #[rat 1 4, rat 1 2, rat 3 4].map (fun s =>
        addUp S.t (mulUp (subUp t' S.t) s)) |>.push t',
      states := S.states ++ P.dense.map (fun w => LinearSys.step_odeCombine S.y (fun i q =>
        mulUp (mulUp h ((k.getD q #[]).getD i zero)) (w.getD q zero)) 7) |>.push y' }

/-- The trials until the horizon is reached. -/
@[step_of LinearSys.simulateOde45Float]
def LinearSys.step_odeLoop (P : LinearSys.step_OdeSetup 𝕋) :
    ℕ → LinearSys.step_OdeState 𝕋 → Option (Array 𝕋 × Array (Array 𝕋))
  | 0, S => if ltStrict S.t P.tFinal then none else some (S.times, S.states)
  | trials + 1, S => if ltStrict S.t P.tFinal then
      LinearSys.step_odeLoop P trials (LinearSys.step_odeTrial P S) else some (S.times, S.states)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The simulation from `x₀`; the first step has the size of the derivative, at most a tenth of the
horizon. -/
def LinearSys.simulateOde45Float (A : Array (Array 𝕋)) (x₀ : Array 𝕋) (tFinal : 𝕋) :
    Option (Array 𝕋 × Array (Array 𝕋)) :=
  let rtol := ratUp (1152921504606847 / 2 ^ 60)                         -- 1e-3
  let threshold := divUp (ratUp (4722366482869645 / 2 ^ 72)) rtol       -- 1e-6 over it
  let P : LinearSys.step_OdeSetup 𝕋 := ⟨A, tFinal, rtol, threshold, LinearSys.step_odeStages,
    LinearSys.step_odeError, LinearSys.step_odeDense⟩
  let slope := LinearSys.step_odeSlope A x₀
  let hmax := mulUp (ratUp (3602879701896397 / 2 ^ 55)) tFinal
  -- the size of the derivative relative to the state
  let rate := (List.range x₀.size).foldl (fun r i => LinearSys.step_odeMax r
    (divUp (absolute (slope.getD i zero))
      (LinearSys.step_odeMax (absolute (x₀.getD i zero)) threshold))) zero
  let rate := divUp rate
    (mulUp (ratUp (3602879701896397 / 2 ^ 52)) (LinearSys.step_odeFifthRoot rtol))
  let size := if ltStrict one (mulUp hmax rate) then divUp one rate else hmax
  LinearSys.step_odeLoop P 1000000 ⟨zero, x₀, slope, size, false, #[zero], #[x₀]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
