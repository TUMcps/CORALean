module

public import CORALean.HybridDynamics.Operations.StoredParallelIsequalFloat
public import CORALean.HybridDynamics.Theorems.StoredAutomatonIsequalFloatWithin

@[expose] public section

/-!
# Parallel hybrid automata found equal agree up to the tolerance

What `IsWithin` states, at any tolerance and whatever the solver returned. A tolerance that is not
positive counts as zero.

## Inputs
* `tol` – the tolerance
* `binds` – the bindings of the inputs of the two automata
* `a` – the components of the first automaton
* `b` – the components of the second automaton

## Hypotheses
* `ha` – every region of `a` has an offset per row
* `hb` – every region of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same bindings, and components that agree up to the tolerance one by one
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

theorem StoredLocation.isequalParallelFloat_within {tol : 𝕋}
    {binds : List (List (ℕ × ℕ)) × List (List (ℕ × ℕ))} {a b : List (List (StoredLocation 𝕋))}
    (ha : ∀ c ∈ a, ∀ l ∈ c, l.IsWellFormed) (hb : ∀ c ∈ b, ∀ l ∈ c, l.IsWellFormed)
    (h : StoredLocation.isequalParallelFloat tol binds a b = true) : -- --- CONCL ---
    binds.1 = binds.2 ∧ List.Forall₂
      (List.Forall₂ (StoredLocation.IsWithin (max (toReal tol) 0))) a b := by -- --- PROOF ---
  simp only [isequalParallelFloat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1, List.forall₂_iff_zip.mpr ⟨h.1.2, fun {x y} hxy => ?_⟩⟩
  exact StoredLocation.isequalListFloat_within (ha x (List.of_mem_zip hxy).1)
    (hb y (List.of_mem_zip hxy).2) (h.2 (x, y) hxy)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
