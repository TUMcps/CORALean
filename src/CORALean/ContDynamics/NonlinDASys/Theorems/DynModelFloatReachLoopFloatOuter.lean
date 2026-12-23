module

public import CORALean.ContDynamics.NonlinDASys.Theorems.ReachLoopFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# The reach of a differential-algebraic system given by expressions

`reachLoopFloat` on the model the oracle builds from the trees of `f` and `g` over `(x, y)`
(`nonlinDASys.reach`): the model encloses the stacked field (`dynModelFloat_encloses`), so
`reachLoopFloat_outer` applies, with no hypothesis on the model left.

## Inputs
* `q` – tuning of the elementary functions
* `f` – trees of the flow, their states being `(x, y)`
* `g` – trees of the constraint
* `sys` – differential-algebraic system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the guesses, CORA's `1.1`
* `floor` – least radius added to the guess of `w`
* `fuel` – iteration bound of both loops
* `points` – points and matrices of the linearizations, one per step
* `R` – start zonotope
* `rel` – relation of the algebraic variables at the start
* `errX` – the last step's bound of the abstraction error
* `errY` – the last step's bound of `w`

## Hypotheses
* `hf` – the flow is the trees' value
* `hg` – the constraint is the trees' value

## Conclusion
* the sets of the steps hold every solution over the horizon, `y` continuous, that starts in `R`
  with the relation `rel`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinDASys.dynModelFloat_reachLoopFloat_outer {q : ℕ} {f : Fin n → DynExpr 𝕋}
    {g : Fin p → DynExpr 𝕋} {sys : NonlinDASys n p m}
    (hf : ∀ x y u, sys.f x y u = fun i => (f i).eval (Fin.append x y) u)
    (hg : ∀ x y u, sys.g x y u = fun i => (g i).eval (Fin.append x y) u) {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge floor : 𝕋} {fuel : ℕ}
    {points : List (NonlinDASys.LoopPoint 𝕋 n p)} {R : Zonotope (Vec 𝕋 n)}
    {rel : NonlinDASys.AlgRelation 𝕋 n p} {errX : Vec 𝕋 n} {errY : Vec 𝕋 p} : -- --- CONCL ---
    ∀ Ss ∈ NonlinDASys.reachLoopFloat (NonlinearSys.dynModelFloat q (n + p) m (Fin.append f g))
        U options enlarge floor fuel points R rel errX errY,
      Ss.length = points.length ∧
      ∀ {x : ℝ → Vec ℝ n} {y : ℝ → Vec ℝ p} {u : ℝ → Vec ℝ m} {z : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((points.length : ℝ) * toReal options.Δt))
          R.toSet U.toSet x y u z →
        ContinuousOn y (Set.Icc 0 ((points.length : ℝ) * toReal options.Δt)) →
        rel.Holds (x 0) (y 0) → ∀ (k : ℕ) (hk : k < Ss.length),
        (∀ t ∈ Set.Icc ((k : ℝ) * toReal options.Δt) (((k : ℝ) + 1) * toReal options.Δt),
          x t ∈ Ss[k].Rti.toSet ∧ y t ∈ (Ss[k].rel.algSet Ss[k].Rti).toSet) ∧
        x (((k : ℝ) + 1) * toReal options.Δt) ∈ Ss[k].Rtp.toSet ∧
          y (((k : ℝ) + 1) * toReal options.Δt) ∈
            (Ss[k].rel.algSet Ss[k].Rtp).toSet := by -- --- PROOF ---
  refine NonlinDASys.reachLoopFloat_outer
    (NonlinearSys.dynModelFloat_encloses fun z u => ?_)
  -- the stacked field, row by row
  have hz : Fin.append (fun i => z (Fin.castAdd p i)) (fun i => z (Fin.natAdd n i)) = z :=
    Fin.append_castAdd_natAdd
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    simp [NonlinDASys.stacked, hf, hg, hz]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
