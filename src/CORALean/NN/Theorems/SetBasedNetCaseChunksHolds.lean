module

public import CORALean.NN.Definitions.SetBasedNetHoldsOnBoxes
public import CORALean.NN.Operations.SetBasedNetCaseChunks
public import Mathlib.Data.List.FinRange
public import CORALean.NN.Theorems.SetBasedNetChunksHolds

@[expose] public section

/-!
# Verified chunk by chunk is verified

A chunk is a property of its own, whose case `i` is the chunk's `i`-th case. The chunks hold every
case, so a claim that holds for each of them holds for all cases.

## Inputs
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `Q` – what to hold of a case and an input
* `rows` – rows of the polytopes of a case
* `most` – most rows of a chunk

## Hypotheses
* `hl` – as many lower as upper ends
* `h` – the claim holds for every chunk, its cases renumbered

## Conclusion
* the claim holds on the boxes of all cases
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The chunks, one after the other, are the cases. -/
private theorem SetBasedNet.aux_flatten (rows : ℕ → ℕ) (most C : ℕ) : -- --- CONCL ---
    (caseChunks rows most C).flatten = List.range C := by -- --- PROOF ---
  have key : ∀ (l : List ℕ) (s : List (List ℕ) × List ℕ × ℕ),
      (((l.foldl (step_chunk rows most) s).2.1.reverse ::
        (l.foldl (step_chunk rows most) s).1).reverse).flatten =
          (s.2.1.reverse :: s.1).reverse.flatten ++ l := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons c l ih =>
      intro s
      rw [List.foldl_cons, ih, step_chunk]
      split_ifs <;> simp
  simpa [caseChunks] using key (List.range C) ([], [], 0)


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.holdsOnBoxes_of_caseChunks {lo hi : List (Vec 𝕋 n)} (hl : lo.length = hi.length)
    {Q : ℕ → Vec ℝ n → Prop} (rows : ℕ → ℕ) (most : ℕ)
    (h : ∀ C ∈ caseChunks rows most lo.length,
      HoldsOnBoxes (C.filterMap (lo[·]?)) (C.filterMap (hi[·]?)) fun i z => Q
      (C.getD i 0) z) : -- --- CONCL ---
    HoldsOnBoxes lo hi Q := by -- --- PROOF ---
  have hf := aux_flatten rows most lo.length
  refine holdsOnBoxes_of_chunks _ (fun c hc => ?_) h fun C hC c hc => ?_
  · rw [hf]
    exact List.mem_range.mpr hc
  · have := List.mem_range.mp (hf ▸ List.mem_flatten.mpr ⟨C, hC, hc⟩)
    exact ⟨this, hl ▸ this⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
