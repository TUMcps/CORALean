module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.ReachPolyAdaptiveFloatOuter

@[expose] public section

/-!
# The oracle's `reachPolyAdaptiveFloat` on dynamics trees encloses the real runs

What `nonlinearSys.reachPolyAdaptive` evaluates, with no hypothesis left on the model:
`reachPolyAdaptiveFloat` on the model the oracle builds from the request's trees (`dynModelFloat`),
for every tree, `tan` and quotients of states included, since a box off their domain is refused:
every run over the covered time is, in each step's window, in that step's set, and at its end in its
time-point set, for the system whose field is the trees' real value.
`dynModelFloat_encloses` discharges the `Encloses` hypothesis of `reachPolyAdaptiveFloat_outer`.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `U` – the input set
* `o` – the options of the adaptive run
* `maxPolyZonoRatio` – the volume ratio above which a set is restructured

## Hypotheses
* `hsys` – the system's field is the trees' value

## Conclusion
* every run is, in each step's window, in that step's set, and at its end in its time-point set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_reachPolyAdaptiveFloat_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m}
    (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {U : Zonotope (Vec 𝕋 m)}
    {o : NonlinearSys.LinReachPolyAdaptiveOptions 𝕋} {maxPolyZonoRatio : 𝕋} :
    ∀ (k : ℕ) {s : NonlinearSys.LinReachPolyAdaptiveState 𝕋 n}
      {ss : List (NonlinearSys.LinReachPolyAdaptiveState 𝕋 n)},
      (NonlinearSys.dynModelFloat p n m f).reachPolyAdaptiveFloat U o maxPolyZonoRatio k s
        = some ss →
      s.t ≤ ((s :: ss).getLast (List.cons_ne_nil _ _)).t ∧
        ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
          sys.IsTrajectory (S := ExactSet)
            (Set.Icc 0 ((((s :: ss).getLast (List.cons_ne_nil _ _)).t - s.t : ℚ) : ℝ))
            s.R.toSet U.toSet x u y →
          ∀ (j : ℕ) (hj : j < ss.length), (∀ t ∈ Set.Icc
            ((((s :: ss)[j]'(Nat.lt_succ_of_lt hj)).t - s.t : ℚ) : ℝ) ((ss[j].t - s.t : ℚ) : ℝ),
            x t ∈ ss[j].Rτ.toSet) ∧ x ((ss[j].t - s.t : ℚ) : ℝ) ∈ ss[j].R.toSet :=
  (NonlinearSys.dynModelFloat_encloses hsys).reachPolyAdaptiveFloat_outer

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
