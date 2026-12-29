module

public import CORALean.HybridDynamics.Definitions.StoredAutomaton
public import CORALean.Global.LinProg.HalfspaceCompact

@[expose] public section

/-!
# Two stored transitions or locations are the same

The meaning of equality for the stored data: the same numbers in the matrices, the same points in
the regions. The rows of a region may differ, and the transitions of a location may stand in any
order.

## Inputs
* `a` – the first object
* `b` – the second object

## Output
* the proposition that the two describe the same object
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The same shapes and the same real numbers in every field. -/
def StoredFields.IsSame (a b : StoredFields 𝕋) : Prop :=
  List.Forall₂ (fun x y => match x, y with
    | none, none => True
    | some x, some y => ∃ h : y.1 = x.1 ∧ y.2.1 = x.2.1, ∀ i j,
        toReal (x.2.2 i j) = toReal (y.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j))
    | _, _ => False) a b

/-- As many coordinates and the same points. -/
def HalfspaceRows.IsSame (P S : HalfspaceRows 𝕋) : Prop :=
  P.n = S.n ∧ P.toSet P.n = S.toSet P.n

/-- The same target, label, reset and guard. -/
def StoredTransition.IsSame (a b : StoredTransition 𝕋) : Prop :=
  a.target = b.target ∧ a.label = b.label ∧ a.reset.IsSame b.reset ∧ a.guard.IsSame b.guard

/-- The same invariant and flow, and the same transitions in some order. -/
def StoredLocation.IsSame (a b : StoredLocation 𝕋) : Prop :=
  a.invariant.IsSame b.invariant ∧ a.flow.IsSame b.flow ∧
    ∃ l, l.Perm b.transitions ∧ List.Forall₂ StoredTransition.IsSame a.transitions l

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
