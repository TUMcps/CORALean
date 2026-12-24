module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ControlNet
public import CORALean.ContDynamics.NeurNetContrSys.Definitions.VerifySpec
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentTree
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ControlNetEnclose
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Joint
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContDynamics.Reach.Operations.Periods
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.Project
public import CORALean.ContSet.Zonotope.Float.Operations.Reduce
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The certificate of a falsified closed loop: a violating step end from one start state

`falsifyTreesFloat` reaches from the point `x₀` under the point input `u` and returns the first
step end `t` whose set lies wholly in violation of a specification active at `t`. Every step's set
also passes a regularity check of the plant on a box around it, by which a run exists.

## Inputs
* `p` – depth of the elementary functions
* `f` – trees of the plant
* `N` – network
* `x₀` – start state
* `u` – external input, held
* `options` – options of the reach
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a period
* `last` – step sizes of the rest
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `specs` – specifications

## Output
* the time of the first violating step end, or `none`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every state of the box `I` violates `s` at the time `t`: outside the window never;
in an unsafe set every row holds on all of `I`, out of a safe set one row fails on all of it. -/
@[step_of NeurNetContrSys.falsifyTreesFloat]
def NeurNetContrSys.step_violates (s : NeurNetContrSys.VerifySpec 𝕋 n) (t : ℚ)
    (I : Interval (Vec 𝕋 n)) : Bool :=
  let P := s.spec.set
  let q : 𝕋 → ℚ := ToRat.toRat
  -- the ends of row `i` over the box, in exact arithmetic
  let ends : Fin P.m → Fin n → ℚ × ℚ := fun i j =>
    (q (P.A i j) * q (I.inf j), q (P.A i j) * q (I.sup j))
  let lower : Fin P.m → ℚ := fun i => ∑ j, min (ends i j).1 (ends i j).2
  let upper : Fin P.m → ℚ := fun i => ∑ j, max (ends i j).1 (ends i j).2
  -- the window, and a polytope without slack or error box
  let inWindow : Bool := decide (∀ w ∈ s.window, w.1 ≤ t ∧ t ≤ w.2)
  let exactSet : Bool := decide ((∀ j, q (P.I_error.inf j) = 0 ∧ q (P.I_error.sup j) = 0) ∧
    (∀ i, q (P.b_error i) = 0) ∧ ∀ i, q (P.be_error i) = 0)
  inWindow && exactSet &&
    match s.spec.kind with
    | .unsafeSet => decide (P.me = 0 ∧ ∀ i, upper i ≤ q (P.b i))
    | _ => decide (∃ i, q (P.b i) < lower i)


/-- Whether the augmented plant `g` passes the regularity check on a box that holds `I` in its
interior, `2^-10` wider on every side. -/
@[step_of NeurNetContrSys.falsifyTreesFloat]
def NeurNetContrSys.step_regular (p : ℕ) (g : Fin (n + m) → DynExpr 𝕋)
    (I : Interval (Vec 𝕋 (n + m))) (U : Interval (Vec 𝕋 e)) : Bool :=
  let δ : 𝕋 := half^[10] one
  let B : Interval (Vec 𝕋 (n + m)) :=
    ⟨fun i => subDown (I.inf i) δ, fun i => addUp (I.sup i) δ⟩
  let wider : Bool := decide (∀ i, (ToRat.toRat (B.inf i) : ℚ) < ToRat.toRat (I.inf i) ∧
    (ToRat.toRat (I.sup i) : ℚ) < ToRat.toRat (B.sup i))
  wider && (List.finRange (n + m)).all fun i => (g i).isRegularCheck p B U

/-- The steps of one period from the augmented set `R` at the time `t`: `inl` the time of the first
violating step end, `inr` the plant's set and the time at the period's end; `none` on failure. -/
@[step_of NeurNetContrSys.falsifyTreesFloat]
def NeurNetContrSys.step_period (p : ℕ) (g : Fin (n + m) → DynExpr 𝕋)
    (fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e) (U : Zonotope (Vec 𝕋 e))
    (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) (specs : List (NeurNetContrSys.VerifySpec 𝕋 n)) :
    List 𝕋 → Zonotope (Vec 𝕋 (n + m)) → Vec 𝕋 (n + m) → ℚ →
      Option (ℚ ⊕ Zonotope (Vec 𝕋 n) × ℚ)
  | [], R, _, t => some (.inr ((R.project (Fin.castAdd m)).materialise, t))
  | Δt :: Δts, R, err, t => do
    -- the sets of the step, as the reach computes them
    let S ← fm.linReachLoopFloat U { options with Δt := Δt } enlarge fuel R err none step
    let Rτ := (S.1.reduce options.ρ).materialise
    let Rt := (S.2.1.reduce options.ρ).materialise
    if NeurNetContrSys.step_regular p g Rτ.interval U.interval then
      -- the time of the step's end, exact, and the plant's states there
      let t' := t + ToRat.toRat Δt
      let I := (Rt.project (Fin.castAdd m)).materialise.interval
      if specs.any fun s => NeurNetContrSys.step_violates s t' I then some (.inl t')
      else NeurNetContrSys.step_period p g fm U options enlarge fuel step specs Δts Rt S.2.2 t'
    else none

/-- The periods from the plant's set `X` at the time `t`, up to the first violating step end. -/
@[step_of NeurNetContrSys.falsifyTreesFloat]
def NeurNetContrSys.step_periods (p : ℕ) (g : Fin (n + m) → DynExpr 𝕋)
    (fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e) (N : ControlNet 𝕋 n m)
    (U : Zonotope (Vec 𝕋 e)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) (specs : List (NeurNetContrSys.VerifySpec 𝕋 n)) :
    List (List 𝕋) → Zonotope (Vec 𝕋 n) → ℚ → Option ℚ
  | [], _, _ => none
  | Δts :: Δtss, X, t => do
    let J ← NeurNetContrSys.joint (N.enclose (S := 𝒵[𝕋])) X
    match ← NeurNetContrSys.step_period p g fm U options enlarge fuel step specs Δts J
        (fun _ => zero) t with
    | .inl t' => some t'
    | .inr (X', t') =>
      NeurNetContrSys.step_periods p g fm N U options enlarge fuel step specs Δtss X' t'


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The first step end at which every run from `x₀` under the input `u` violates a specification,
or `none`. -/
def NeurNetContrSys.falsifyTreesFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (N : ControlNet 𝕋 n m)
    (x₀ : Vec 𝕋 n) (u : Vec 𝕋 e) (options : LinearSys.ReachFloatOptions 𝕋) (dt tFinal : ℚ)
    (Δts last : List 𝕋) (enlarge : 𝕋) (fuel : ℕ) (step : NonlinearSys.LinearStep)
    (specs : List (NeurNetContrSys.VerifySpec 𝕋 n)) : Option ℚ := do
  -- 1. the augmented plant and the periods of the horizon, every step of positive size
  let g := NeurNetContrSys.augmentTree f m
  let Δtss ← Reach.periods dt tFinal Δts last
  if !(Δtss.all fun δ => δ.all fun Δt => decide (0 < (ToRat.toRat Δt : ℚ))) then none
  else
    -- 2. the reach from the point, step by step, until a step end violates
    NeurNetContrSys.step_periods p g (NonlinearSys.dynModelFloat p (n + m) e g) N
      (Interval.point u).zonotope options enlarge fuel step specs Δtss
      (Interval.point x₀).zonotope 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
