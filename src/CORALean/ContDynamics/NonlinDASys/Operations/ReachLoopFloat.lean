module

public import CORALean.ContDynamics.NonlinDASys.Operations.LinReachLoopFloat

@[expose] public section

/-!
# Reach of a differential-algebraic system by the float step

One step (`linReachLoopFloat`) per point given, both sets reduced to order `options.ρ` as CORA's
`post` does, each step starting from the end set, the relation and the bounds of the last one. The
points are free: whoever runs the reach may compute each one from the last end set.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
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

## Output
* the steps, or none if one fails
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The steps from `R` with the algebraic variables in the relation `rel`, one per point. -/
def NonlinDASys.reachLoopFloat (fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge floor : 𝕋)
    (fuel : ℕ) (points : List (NonlinDASys.LoopPoint 𝕋 n p)) (R : Zonotope (Vec 𝕋 n))
    (rel : NonlinDASys.AlgRelation 𝕋 n p) (errX : Vec 𝕋 n) (errY : Vec 𝕋 p) :
    Option (List (NonlinDASys.LoopStep 𝕋 n p)) :=
  match points with
  | [] => some []
  | P :: points => do
    let S ← NonlinDASys.linReachLoopFloat fm U options enlarge floor fuel P R rel errX errY
    let S := { S with                                                -- post: the order kept
      Rti := (Reduce.reduce S.Rti options.ρ).materialise
      Rtp := (Reduce.reduce S.Rtp options.ρ).materialise }
    let rest ← NonlinDASys.reachLoopFloat fm U options enlarge floor fuel points S.Rtp S.rel
      S.errX S.errY
    pure (S :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
