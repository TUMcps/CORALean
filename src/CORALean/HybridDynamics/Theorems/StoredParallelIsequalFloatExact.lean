module

public import CORALean.HybridDynamics.Operations.StoredParallelIsequalFloat
public import CORALean.HybridDynamics.Theorems.StoredAutomatonIsequalFloatExact

@[expose] public section

/-!
# Parallel automata found equal without a tolerance are the same

## Inputs
* `tol` – the tolerance
* `binds` – the bindings of the inputs of both automata
* `a` – the components of the first automaton
* `b` – the components of the second automaton

## Hypotheses
* `tol_nonpos` – the tolerance is not positive
* `ha` – every region of `a` has an offset per row
* `hb` – every region of `b` has an offset per row
* `h` – the answer is `true`

## Conclusion
* the same bindings, and the same components in the same order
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

theorem StoredLocation.isequalParallelFloat_exact {tol : 𝕋}
    {binds : List (List (ℕ × ℕ)) × List (List (ℕ × ℕ))} {a b : List (List (StoredLocation 𝕋))}
    (tol_nonpos : toReal tol ≤ 0) (ha : ∀ c ∈ a, ∀ l ∈ c, l.IsWellFormed)
    (hb : ∀ c ∈ b, ∀ l ∈ c, l.IsWellFormed)
    (h : StoredLocation.isequalParallelFloat tol binds a b = true) : -- --- CONCL ---
    binds.1 = binds.2 ∧
      List.Forall₂ (List.Forall₂ StoredLocation.IsSame) a b := by -- --- PROOF ---
  simp only [isequalParallelFloat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1, List.forall₂_iff_zip.mpr ⟨h.1.2, fun {x y} hxy => ?_⟩⟩
  exact StoredLocation.isequalListFloat_exact tol_nonpos (ha x (List.of_mem_zip hxy).1)
    (hb y (List.of_mem_zip hxy).2) (h.2 (x, y) hxy)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
