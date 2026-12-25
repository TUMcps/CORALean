module

public import CORALean.ContDynamics.NonlinDASys.Operations.CheckDecomposition

@[expose] public section

/-!
# An accepted decomposition owns every state and every algebraic variable

The check compares the stored entries exactly, so an owned row has an entry whose real value is not
zero in the selection matrix of some subsystem.

## Inputs
* `d` – decomposition

## Hypotheses
* `h` – the check accepts `d`

## Conclusion
* every state is selected by some row of some subsystem's `X`, and every algebraic variable by
  some row of some subsystem's `Y`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem aux_owns {k : ℕ} {M : List ((r : ℕ) × Mat 𝕋 r k)}
    (h : NonlinDASys.step_ownsColumns M = true) (j : Fin k) : -- --- CONCL ---
    ∃ A ∈ M, ∃ i, toReal (A.2 i j) ≠ 0 := by -- --- PROOF ---
  -- the column `j` of all matrices has a nonzero entry
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  rw [Bool.and_eq_true] at hj
  obtain ⟨x, hx, hne⟩ := List.any_eq_true.mp hj.2
  obtain ⟨A, hA, hxA⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hxA
  -- and the exact value of an entry is its real value
  refine ⟨A, hA, i, ?_⟩
  rw [← ToRat.toReal_toRat]
  exact_mod_cast of_decide_eq_true hne


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinDASys.DecompositionIn.ownsAll_owns {d : NonlinDASys.DecompositionIn 𝕋 n p m}
    (h : d.ownsAll = true) : -- --- CONCL ---
    (∀ j, ∃ s ∈ d.subsystems, ∃ i, toReal (s.X i j) ≠ 0) ∧
      ∀ j, ∃ s ∈ d.subsystems, ∃ i, toReal (s.Y i j) ≠ 0 := by -- --- PROOF ---
  simp only [NonlinDASys.DecompositionIn.ownsAll, Bool.and_eq_true] at h
  obtain ⟨⟨-, hX⟩, hY⟩ := h
  -- a matrix of the list is the one of a subsystem
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨A, hA, hi⟩ := aux_owns hX j
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    exact ⟨s, hs, hi⟩
  · obtain ⟨A, hA, hi⟩ := aux_owns hY j
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    exact ⟨s, hs, hi⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
