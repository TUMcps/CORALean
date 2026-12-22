module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyAdaptiveFloatOuter

@[expose] public section

/-!
# The oracle's `linReachPolyAdaptiveFloat` on dynamics trees encloses the real runs

What `nonlinearSys.linReachPolyAdaptive` evaluates, with no hypothesis left on the model:
`linReachPolyAdaptiveFloat` on the model the oracle builds from the request's trees
(`dynModelFloat`), for every tree, `tan` and quotients of states included, since a box off their
domain is refused: every run over the step is in the time-interval set, and at its end
in the end set, for the system whose field is the trees' real value. `dynModelFloat_encloses`
discharges the `Encloses` hypothesis of `linReachPolyAdaptiveFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `U` – the input set
* `o` – the options of the adaptive run
* `st` – the state the step starts from

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* every run over the step is in the time-interval set, and at its end in the end set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_linReachPolyAdaptiveFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {U : Zonotope (Vec 𝕋 m)}
    {o : NonlinearSys.LinReachPolyAdaptiveOptions 𝕋}
    {st : NonlinearSys.LinReachPolyAdaptiveState 𝕋 n} :
    ∀ s' ∈ (NonlinearSys.dynModelFloat p n m f).linReachPolyAdaptiveFloat U o st,
      st.t < s'.t ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 ((s'.t - st.t : ℚ) : ℝ)) st.R.toSet U.toSet x u
          y →
        (∀ t ∈ Set.Icc 0 ((s'.t - st.t : ℚ) : ℝ), x t ∈ s'.Rτ.toSet) ∧
          x ((s'.t - st.t : ℚ) : ℝ) ∈ s'.R.toSet :=
  (NonlinearSys.dynModelFloat_encloses hsys).linReachPolyAdaptiveFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
