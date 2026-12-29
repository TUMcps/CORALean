module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Reduce
public import CORALean.Global.LinProg.Certify.Operations.RefutesBox

@[expose] public section

/-!
# The certificate of a falsified run of a nonlinear system

CORA.cpp's `falsify` finds a start state and an input held over each of a list of steps by
simulation. `falsifyTreesFloat` reaches from the state under these inputs, checks after every step
that the system is regular on a box around the step's set, by which a run exists, and at the end
that the whole box of the output violates the specification.

## Inputs
* `p` – depth of the elementary functions
* `f` – trees of the system
* `g` – trees of the output
* `options` – options of the reach
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `H` – the rows of the specification's set
* `isUnsafe` – whether the set is to be avoided, else it is the safe one
* `x₀` – start state
* `steps` – the length of every step and the input held over it
* `u` – the input that the output reads at the end

## Output
* whether the run is proved to violate the specification at the end of the steps
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m r : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether the trees are regular on a box that holds `I` in its interior, `2^-10` wider on every
side. -/
@[step_of NonlinearSys.falsifyTreesFloat]
def NonlinearSys.step_wider (p : ℕ) (f : Fin n → DynExpr 𝕋) (I : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) : Bool :=
  let δ : 𝕋 := half^[10] one
  let B : Interval (Vec 𝕋 n) := ⟨fun i => subDown (I.inf i) δ, fun i => addUp (I.sup i) δ⟩
  let wider : Bool := decide (∀ i, (ToRat.toRat (B.inf i) : ℚ) < ToRat.toRat (I.inf i) ∧
    (ToRat.toRat (I.sup i) : ℚ) < ToRat.toRat (B.sup i))
  wider && (List.finRange n).all fun i => (f i).isRegularCheck p B U

/-- The set after the steps from `R`, whose abstraction error starts from `err`; none if a step
fails or leaves the domain. -/
@[step_of NonlinearSys.falsifyTreesFloat]
def NonlinearSys.step_endSet (p : ℕ) (f : Fin n → DynExpr 𝕋)
    (fm : NonlinearSys.FloatHessModel 𝕋 n m) (options : LinearSys.ReachFloatOptions 𝕋)
    (enlarge : 𝕋) (fuel : ℕ) (step : NonlinearSys.LinearStep) :
    List (𝕋 × Vec 𝕋 m) → Zonotope (Vec 𝕋 n) → Vec 𝕋 n → Option (Zonotope (Vec 𝕋 n))
  | [], R, _ => some R
  | (Δt, u) :: steps, R, err => do
    let U := (Interval.point u).zonotope
    let S ← fm.linReachLoopFloat U { options with Δt := Δt } enlarge fuel R err none step
    let I := (S.1.reduce options.ρ).materialise.interval
    if NonlinearSys.step_wider p f I U.interval then
      NonlinearSys.step_endSet p f fm options enlarge fuel step steps
        (S.2.1.reduce options.ρ).materialise S.2.2
    else none


-- =====================================  MAIN DEFINITION  ====================================== --

def NonlinearSys.falsifyTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (g : Fin r → DynExpr 𝕋)
    (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) (H : HalfspaceRows 𝕋) (isUnsafe : Bool) (x₀ : Vec 𝕋 n)
    (steps : List (𝕋 × Vec 𝕋 m)) (u : Vec 𝕋 m) : Bool :=
  let R := NonlinearSys.step_endSet p f (NonlinearSys.dynModelFloat p n m f) options enlarge fuel
    step steps (Interval.point x₀).zonotope fun _ => zero
  R.any fun R =>
    -- the box of the output, and whether it lies wholly in violation
    let X := R.interval
    let U := Interval.point u
    let Y : Interval (Vec 𝕋 r) := ⟨fun i => ((g i).encloseFloat p X U).inf 0,
      fun i => ((g i).encloseFloat p X U).sup 0⟩
    (List.finRange r).all (fun i => (g i).isRegularCheck p X U) &&
      H.refutesBox isUnsafe (fun i => ToRat.toRat (Y.inf i)) fun i => ToRat.toRat (Y.sup i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
