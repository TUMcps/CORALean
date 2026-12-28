module

public import Mathlib.Analysis.Normed.Order.Lattice

@[expose] public section

/-!
# Two stored fields within a tolerance

`IsFieldWithin tol a b`: both fields absent, or both present with one shape and every entry within
`tol` in MATLAB's sense, absolutely or relative to the smaller magnitude.

## Inputs
* `tol` – tolerance
* `a` – field of the first object
* `b` – field of the second

## Output
* whether both fields are absent or agree entry by entry within `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Both absent, or one shape and every entry within `tol`. -/
def LinearSys.IsFieldWithin (tol : ℝ)
    (a b : Option (Σ r c : ℕ, Fin r → Fin c → ℝ)) : Prop :=
  match a, b with
  | none, none => True
  | some a, some b => ∃ h : b.1 = a.1 ∧ b.2.1 = a.2.1, ∀ i j,
      |a.2.2 i j - b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j)| ≤ tol ∨
        |a.2.2 i j - b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j)|
          ≤ tol * min |a.2.2 i j| |b.2.2 (Fin.cast h.1.symm i) (Fin.cast h.2.symm j)|
  | _, _ => False

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
