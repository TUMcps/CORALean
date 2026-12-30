module

public import CORALean.ContDynamics.NonlinearSys.Theorems.CheckTrajectorySound
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# The oracle's check of a trajectory, for the model of the request's trees

What `global.checkTrajectory` evaluates, with no hypothesis left on the model.

## Inputs
* `p` – the tuning of the elementary functions
* `f` – the tree of each component
* `sys` – the system the trees denote
* `alg` – abstraction algorithm
* `η` – Taylor terms of each step
* `ρ` – zonotope order of each step
* `steps` – steps per segment
* `tol` – tolerance
* `x0` – start point
* `segs` – segments of the simulated trajectory
* `ends` – states of the exact system

## Hypotheses
* `hsys` – the system's field is the trees' value
* `h` – the check accepts
* `hc` – the exact states at the ends of the segments

## Conclusion
* every exact state is within `tol` of the simulated state of its segment
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.dynModelFloat_checkTrajectory_outer {p : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinearSys n m} (hsys : ∀ x u, sys.f x u = fun i => (f i).eval x u)
    {alg : NonlinearSys.LinReachAlg} {η ρ steps : ℕ} {tol : ℚ} {x0 : Vec 𝕋 n}
    {segs : List (NonlinearSys.TrajSegment 𝕋 n m)}
    (h : (NonlinearSys.dynModelFloat p n m f).checkTrajectory alg η ρ steps tol
      (Zonotope.point x0) segs = some true)
    {ends : List (Vec ℝ n)} (hc : sys.IsChain steps segs (toRealVec x0) ends) : -- --- CONCL ---
    List.Forall₂ (fun s e => ∀ i, |e i - toReal (s.x i)| ≤ (tol : ℝ))
      segs ends := by -- --- PROOF ---
  exact (NonlinearSys.dynModelFloat_encloses hsys).checkTrajectory_sound segs h
    (by rw [Zonotope.toSet_point]; exact rfl) hc

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
