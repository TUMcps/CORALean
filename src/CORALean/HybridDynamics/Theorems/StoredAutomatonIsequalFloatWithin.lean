module

public import CORALean.HybridDynamics.Operations.Basic
public import CORALean.HybridDynamics.Theorems.StoredLocationIsequalFloatWithin

@[expose] public section

/-!
# Hybrid automata found equal agree up to the tolerance

What `IsWithin` states, at any tolerance and whatever the solver returned. A tolerance that is not
positive counts as zero.

## Inputs
* `tol` – the tolerance
* `a` – the locations of the first automaton
* `b` – the locations of the second automaton

## Hypotheses
* `ha` – every region of `a` has an offset per row
* `hb` – every region of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* as many locations, the same up to the tolerance one by one
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem StoredLocation.isequalListFloat_within {tol : 𝕋} {a b : List (StoredLocation 𝕋)}
    (ha : ∀ l ∈ a, l.IsWellFormed) (hb : ∀ l ∈ b, l.IsWellFormed)
    (h : StoredLocation.isequalListFloat tol a b = true) :
    List.Forall₂ (StoredLocation.IsWithin (max (toReal tol) 0)) a b := by
  simp only [isequalListFloat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact List.forall₂_iff_zip.mpr ⟨h.1, fun {x y} hxy => StoredLocation.isequalFloat_within
    (ha x (List.of_mem_zip hxy).1) (hb y (List.of_mem_zip hxy).2) (h.2 (x, y) hxy)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
