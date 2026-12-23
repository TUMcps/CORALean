module

public import CORALean.ContDynamics.NonlinDASys.NonlinDASys
public import CORALean.ContDynamics.NonlinearSys.NonlinearSys

@[expose] public section

/-!
# `NonlinDASys.stacked`: flow and constraint as one field

The field `(f, g)` over the stacked state `(x, y)`: what a float model of the two together encloses.

## Inputs
* `sys` – differential-algebraic system

## Output
* the system of the stacked field
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n p m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The field `(f, g)` over the stacked state `(x, y)`, without an output. -/
noncomputable def NonlinDASys.stacked (sys : NonlinDASys n p m) : NonlinearSys (n + p) m where
  f z u :=
    let x : Vec ℝ n := fun i => z (Fin.castAdd p i)
    let y : Vec ℝ p := fun i => z (Fin.natAdd n i)
    Fin.append (sys.f x y u) (sys.g x y u)
  q := 0
  g _ _ := 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
