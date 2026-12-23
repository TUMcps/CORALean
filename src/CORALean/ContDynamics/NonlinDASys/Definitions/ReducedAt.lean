module

public import CORALean.ContDynamics.NonlinDASys.Definitions.LoopStep
public import CORALean.ContDynamics.NonlinDASys.NonlinDASys
public import CORALean.ContDynamics.NonlinearSys.NonlinearSys

@[expose] public section

/-!
# `NonlinDASys.reducedAt`: the constraint added to the flow

The field `(f - M g, -N g)` over the states `(x, w)`, `y = y✱ - S (x - x✱) + w`, for the point and
the matrices of a `LoopPoint`. Where the constraint holds, its first part is `f` and its second is
zero, whatever the matrices are.

## Inputs
* `sys` – differential-algebraic system
* `P` – point and matrices

## Output
* the system over `(x, w)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(f - M g, -N g)` at `y = y✱ - S (x - x✱) + w`, over the states `(x, w)`. -/
noncomputable def NonlinDASys.reducedAt (sys : NonlinDASys n p m)
    (P : NonlinDASys.LoopPoint 𝕋 n p) : NonlinearSys (n + p) m where
  f v u :=
    let x : Vec ℝ n := fun i => v (Fin.castAdd p i)
    let y := toRealVec P.ys - toRealMat P.S *ᵥ (x - toRealVec P.xs) + fun i => v (Fin.natAdd n i)
    Fin.append (sys.f x y u - toRealMat P.M *ᵥ sys.g x y u) (-(toRealMat P.N *ᵥ sys.g x y u))
  q := 0
  g _ _ := 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
