module

public import CORALean.ContSet.VPolytope.Float.Operations.Basic

@[expose] public section

/-!
# A vertex polytope is empty exactly if it has no vertex

## Inputs
* `P` – vertex polytope of vectors or of matrices

## Hypotheses
* none

## Conclusion
* `hasNoVertex` answers `true` exactly if the set of the stored vertices has no point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {α β : Type} [RealImage α β] [AddCommGroup β] [Module ℝ β]


-- =======================================  MAIN THEOREM  ======================================= --

theorem VPolytope.hasNoVertex_iff (P : VPolytope α) : -- --- CONCL ---
    P.hasNoVertex = true ↔ (P.nominal (β := β)).toSet = ∅ := by -- --- PROOF ---
  simp only [VPolytope.hasNoVertex, beq_iff_eq, Set.eq_empty_iff_forall_notMem]
  constructor
  -- without a vertex no weights sum to one
  · rintro h x ⟨w, -, hw, -⟩
    have : IsEmpty (Fin (P.nominal (β := β)).k) := by
      show IsEmpty (Fin P.k)
      rw [h]
      infer_instance
    simp at hw
  -- with one, the first vertex is a point of the set
  · intro h
    by_contra hk
    let l : Fin (P.nominal (β := β)).k := ⟨0, Nat.pos_of_ne_zero hk⟩
    refine h ((P.nominal (β := β)).V l) ⟨Pi.single l 1, fun j => ?_, ?_, ?_⟩
    · rcases eq_or_ne j l with rfl | hj
      · simp
      · simp [hj]
    · simp
    · simp [Pi.single_apply, ite_smul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
