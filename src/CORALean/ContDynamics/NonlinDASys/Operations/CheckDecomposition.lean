module

public import CORALean.ContDynamics.NonlinDASys.Definitions.LinErrorInFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `NonlinDASys.DecompositionIn.ownsAll`, whether a decomposition owns every row

A decomposition computes the remainder of a state or a constraint in a subsystem that owns it, so
CORA.cpp refuses one that leaves a state or a constraint to no subsystem. A row is owned where its
column of a selection matrix, `X` for a state and `Y` for an algebraic variable, has an entry that
is not zero. The entries are compared exactly, and a `NaN` entry refuses the decomposition.

## Inputs
* `d` – decomposition

## Output
* true when there is a subsystem and every state and every algebraic variable is owned
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether every column of the matrices `M` has a nonzero entry in one of them, and no `NaN`. -/
@[step_of NonlinDASys.DecompositionIn.ownsAll]
def NonlinDASys.step_ownsColumns {k : ℕ} (M : List ((r : ℕ) × Mat 𝕋 r k)) : Bool :=
  (List.finRange k).all fun j =>
    let column := M.flatMap fun A => (List.finRange A.1).map fun i => A.2 i j
    column.all (fun x => !ToRat.isNaN x) && column.any fun x => decide (ToRat.toRat x ≠ 0)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether `d` has a subsystem and owns every state and every algebraic variable. -/
def NonlinDASys.DecompositionIn.ownsAll (d : NonlinDASys.DecompositionIn 𝕋 n p m) : Bool :=
  !d.subsystems.isEmpty
    && NonlinDASys.step_ownsColumns (d.subsystems.map fun s => ⟨s.ni, s.X⟩)
    && NonlinDASys.step_ownsColumns (d.subsystems.map fun s => ⟨s.pi, s.Y⟩)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
