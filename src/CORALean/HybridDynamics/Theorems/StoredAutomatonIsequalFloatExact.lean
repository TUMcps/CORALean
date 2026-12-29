module

public import CORALean.HybridDynamics.Operations.Basic
public import CORALean.HybridDynamics.Theorems.StoredLocationIsequalFloatExact

@[expose] public section

/-!
# Hybrid automata found equal without a tolerance are the same

## Inputs
* `tol` – the tolerance
* `a` – the locations of the first automaton
* `b` – the locations of the second automaton

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `ha` – every region of `a` has an offset per row
* `hb` – every region of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same locations in the same order
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredLocation.isequalListFloat_exact {tol : 𝕋} {a b : List (StoredLocation 𝕋)}
    (tol_nonpos : toReal tol ≤ 0) (ha : ∀ l ∈ a, l.IsWellFormed) (hb : ∀ l ∈ b, l.IsWellFormed)
    (h : StoredLocation.isequalListFloat tol a b = true) :
    List.Forall₂ StoredLocation.IsSame a b := by
  simp only [isequalListFloat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact List.forall₂_iff_zip.mpr ⟨h.1, fun {x y} hxy => StoredLocation.isequalFloat_exact tol_nonpos
    (ha x (List.of_mem_zip hxy).1) (hb y (List.of_mem_zip hxy).2) (h.2 (x, y) hxy)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
