module

public import CORALean.ContDynamics.NonlinDASys.Operations.AlgBoundFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopAtFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.StatesToInputsFloat
public import CORALean.ContSet.Zonotope.Float.Operations.CartProd

@[expose] public section

/-!
# One step of a differential-algebraic system with its error loops, in floats

On a solution `g = 0`, so `ẋ = f - M g` for any `M`: with `y = y✱ - S (x - x✱) + w` an ordinary
system in `x` with the inputs `(w, u)`, stepped by `linReachLoopAtFloat`. The box `[-a, a]` of `w`
is a guess, accepted once the bound of `w` over the states found (`algBoundFloat`) lies strictly
inside it; else the next guess is that bound. The guess covers the start: the relation given,
rewritten about the new point, or the bound over it where that is larger than the last step's.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the guesses, CORA's `1.1`
* `floor` – least radius added to the guess of `w`
* `fuel` – iteration bound of both loops
* `P` – point and matrices of the linearization
* `R` – start zonotope
* `rel` – relation of the algebraic variables at the start
* `errX` – the last step's bound of the abstraction error
* `errY` – the last step's bound of `w`

## Output
* the step, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box of `w` at the start: `W + (y' - y✱) + S (x' - x✱) + (S - S') (X - x')` for the relation
`(x', y', S', W)`. -/
@[step_of NonlinDASys.linReachLoopFloat]
def NonlinDASys.step_startBox (P : NonlinDASys.LoopPoint 𝕋 n p)
    (rel : NonlinDASys.AlgRelation 𝕋 n p) (X : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 p) :=
  let dy := Interval.plus (Interval.point rel.ys) (Interval.point (-P.ys))
  let dx := Interval.plus (Interval.point rel.xs) (Interval.point (-P.xs))
  let dS := Interval.matPlus (Interval.point P.S) (Interval.point (-rel.S))
  (Interval.plus (Interval.plus rel.W dy) (Interval.plus
    (Interval.mtimesIntervalMat (Interval.point P.S) dx.materialise)
    (Interval.mtimesIntervalMat dS.materialiseMat
      (Interval.plus X (Interval.point (-rel.xs))).materialise))).materialise

/-- The radius applied for the bound `e`: `1.1 e`, and `floor` more. -/
@[step_of NonlinDASys.linReachLoopFloat]
def NonlinDASys.step_applied (enlarge floor : 𝕋) (e : Vec 𝕋 p) : Vec 𝕋 p :=
  fun i => addUp (mulUp enlarge (e i)) floor

/-- The bound of `|w|` at the start: that of the box `W₀`, or of `algBoundFloat` over it where the
radius applied for the last step's bound does not hold `W₀`. -/
@[step_of NonlinDASys.linReachLoopFloat]
def NonlinDASys.step_startBound (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (U : Zonotope (Vec 𝕋 m)) (P : NonlinDASys.LoopPoint 𝕋 n p) (X : Interval (Vec 𝕋 n))
    (W₀ : Interval (Vec 𝕋 p)) (a : Vec 𝕋 p) : Option (Vec 𝕋 p) :=
  if ∀ i, ltStrict (W₀.normMag i) (a i) = true then some W₀.normMag
  else (NonlinDASys.algBoundFloat fm P U.c X W₀ U.interval).map (·.normMag)

/-- The passes from the bounds `errX`, `e`, where `|w| ≤ s` at the start: the first one whose bound
of `w` is strictly within the radius it applied. -/
@[step_of NonlinDASys.linReachLoopFloat]
def NonlinDASys.step_algLoop (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge floor : 𝕋)
    (passes : ℕ) (P : NonlinDASys.LoopPoint 𝕋 n p) (R : Zonotope (Vec 𝕋 n)) (errX : Vec 𝕋 n)
    (s : Vec 𝕋 p) : ℕ → Vec 𝕋 p → Option (NonlinDASys.LoopStep 𝕋 n p)
  | 0, _ => none
  | fuel + 1, e => do
    let a := (Interval.point (NonlinDASys.step_applied enlarge floor e)).materialise.inf
    let W : Interval (Vec 𝕋 p) := ⟨-a, a⟩                            -- the guess of w
    let S ← (NonlinDASys.algModel fm P).statesToInputs.linReachLoopAtFloat P.xs
      (W.zonotope.cartProd U).materialise options enlarge passes R errX none .closedForm
    let Rti := S.1.materialise
    let K ← NonlinDASys.algBoundFloat fm P U.c Rti.interval.materialise W U.interval
    let e' := (Interval.point K.normMag).materialise.inf
    let next : Vec 𝕋 p := fun i => maximum (e' i) (s i)
    if ∀ i, ltStrict (s i) (a i) = true ∧ ltStrict (e' i) (a i) = true then
      some ⟨Rti, S.2.1.materialise, ⟨P.xs, P.ys, P.S, K⟩, S.2.2, e'⟩
    else NonlinDASys.step_algLoop fm U options enlarge floor passes P R errX s fuel next


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The step from `R` with the algebraic variables in the relation `rel`. -/
def NonlinDASys.linReachLoopFloat (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge floor : 𝕋)
    (fuel : ℕ) (P : NonlinDASys.LoopPoint 𝕋 n p) (R : Zonotope (Vec 𝕋 n))
    (rel : NonlinDASys.AlgRelation 𝕋 n p) (errX : Vec 𝕋 n) (errY : Vec 𝕋 p) :
    Option (NonlinDASys.LoopStep 𝕋 n p) := do
  let X := R.interval.materialise
  let s ← NonlinDASys.step_startBound fm U P X (NonlinDASys.step_startBox P rel X)
    (NonlinDASys.step_applied enlarge floor errY)                   -- w at the start
  let s := (Interval.point s).materialise.inf
  NonlinDASys.step_algLoop fm U options enlarge floor fuel P R errX s fuel
    fun i => maximum (errY i) (s i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
