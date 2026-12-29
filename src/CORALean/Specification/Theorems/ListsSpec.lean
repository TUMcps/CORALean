module

public import CORALean.Specification.Operations.Basic

@[expose] public section

/-!
# The list operations keep what has to hold

Whatever it means for one specification to hold (`Holds`): the joined list holds if and only if
both lists do, an empty list holds, and the two parts of `splitLogic` together hold if and only if
the list does, the second part being exactly the logic ones.

## Inputs
* `Holds` – what it means for a specification to hold
* `isLogic` – which specifications are logic formulas
* `first` – a list
* `second` – a further list

## Hypotheses
* none

## Conclusion
* the three statements above
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {σ : Type}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Specification.lists_spec (Holds : σ → Prop) (isLogic : σ → Bool)
    (first second : List σ) : -- --- CONCL ---
    ((∀ s ∈ Specification.addList first second, Holds s) ↔
        (∀ s ∈ first, Holds s) ∧ ∀ s ∈ second, Holds s) ∧
      (Specification.isemptyList first = true → ∀ s ∈ first, Holds s) ∧
      ((∀ s ∈ first, Holds s) ↔
        (∀ s ∈ (Specification.splitLogic isLogic first).1, Holds s) ∧
          ∀ s ∈ (Specification.splitLogic isLogic first).2, Holds s) ∧
      ∀ s ∈ first, (s ∈ (Specification.splitLogic isLogic first).2 ↔ isLogic s = true)
      := by -- --- PROOF ---
  refine ⟨List.forall_mem_append, fun h s hs => ?_, ?_, fun s hs => ?_⟩
  -- an empty list has no member
  · rw [Specification.isemptyList, List.isEmpty_iff] at h
    exact absurd (h ▸ hs) List.not_mem_nil
  -- every member is in exactly one part
  · simp only [Specification.splitLogic, List.mem_filter]
    constructor
    · exact fun h => ⟨fun s hs => h s hs.1, fun s hs => h s hs.1⟩
    · intro h s hs
      cases hl : isLogic s with
      | true => exact h.2 s ⟨hs, hl⟩
      | false => exact h.1 s ⟨hs, by simp [hl]⟩
  · simp [Specification.splitLogic, List.mem_filter, hs]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
