module

public import CORALean.ContDynamics.LinearSys.Definitions.FieldWithin
public import CORALean.Global.LinProg.Certify.Definitions.RowsWithin
public import CORALean.HybridDynamics.Definitions.StoredAutomaton

@[expose] public section

/-!
# Two stored transitions or locations are the same up to a tolerance

What an equal answer at the tolerance `t` means: the numbers of the matrices agree up to `t`,
absolutely or relative to the smaller one (`LinearSys.IsFieldWithin`), and each region lies in the
other one with its rows enlarged by `t` (`HalfspaceRows.IsWithin`). Targets and labels are the same.
The transitions of a location may stand in any order.

## Inputs
* `t` – the tolerance
* `a` – the first object
* `b` – the second object

## Output
* the proposition that the two describe the same object up to the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The same shapes, and the real numbers of every field agree up to `t`. -/
def StoredFields.IsWithin (t : ℝ) (a b : StoredFields 𝕋) : Prop :=
  let real := Option.map fun x : (Σ r c : ℕ, Fin r → Fin c → 𝕋) =>
    (⟨x.1, x.2.1, fun i j => toReal (x.2.2 i j)⟩ : Σ r c : ℕ, Fin r → Fin c → ℝ)
  List.Forall₂ (fun x y => LinearSys.IsFieldWithin t (real x) (real y)) a b

/-- The same target and label, reset and guard up to `t`. -/
def StoredTransition.IsWithin (t : ℝ) (a b : StoredTransition 𝕋) : Prop :=
  a.target = b.target ∧ a.label = b.label ∧ a.reset.IsWithin t b.reset ∧ a.guard.IsWithin t b.guard

/-- The invariant, the flow and, in some order, the transitions up to `t`. -/
def StoredLocation.IsWithin (t : ℝ) (a b : StoredLocation 𝕋) : Prop :=
  a.invariant.IsWithin t b.invariant ∧ a.flow.IsWithin t b.flow ∧
    ∃ l, l.Perm b.transitions ∧ List.Forall₂ (StoredTransition.IsWithin t) a.transitions l

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
