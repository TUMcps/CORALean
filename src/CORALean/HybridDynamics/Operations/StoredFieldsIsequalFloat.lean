module

public import CORALean.HybridDynamics.Definitions.StoredAutomaton
public import CORALean.ContDynamics.LinearSys.Operations.IsequalFloat

@[expose] public section

/-!
# The matrices of two resets or flows compared

CORA.cpp's comparison of the matrices of a reset or a flow: `LinearSys.isequalFloat` at a positive
tolerance; without one the numbers themselves, which is what that comparison comes to at the
machine's subtraction, and the only form that proves equality for every scalar.

## Inputs
* `tol` – tolerance, none unless positive
* `x` – the matrices of the first object
* `y` – the matrices of the second

## Output
* whether every matrix agrees
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Both absent, or one shape and the same numbers. -/
@[step_of StoredFields.isequalFloat]
def StoredFields.step_sameField : Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) →
    Option (Σ r c : ℕ, Fin r → Fin c → 𝕋) → Bool
  | none, none => true
  | some a, some b =>
    if h : b.1 = a.1 ∧ b.2.1 = a.2.1 then
      (List.finRange a.1).all fun i => (List.finRange a.2.1).all fun j =>
        let v := b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j)
        le (a.2.2 i j) v && le v (a.2.2 i j)
    else false
  | _, _ => false


-- =====================================  MAIN DEFINITION  ====================================== --

def StoredFields.isequalFloat (tol : 𝕋) (x y : StoredFields 𝕋) : Bool :=
  if ltStrict zero tol then LinearSys.isequalFloat tol x y
  else x.length == y.length && (x.zip y).all fun p => StoredFields.step_sameField p.1 p.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
