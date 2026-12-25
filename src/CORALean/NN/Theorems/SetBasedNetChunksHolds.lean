module

public import CORALean.NN.Definitions.SetBasedNetHoldsOnBoxes

@[expose] public section

/-!
# A claim on every part of the cases is one on all of them

A part of the cases is a property of its own, whose case `i` is the part's `i`-th case. The parts
may overlap and stand in any order; together they hold every case.

## Inputs
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `Q` – what to hold of a case and an input
* `chunks` – the cases of each part

## Hypotheses
* `hc` – every case is in a part
* `h` – the claim holds for every part, its cases renumbered
* `hr` – a part holds only cases with a box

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.holdsOnBoxes_of_chunks {lo hi : List (Vec 𝕋 n)} {Q : ℕ → Vec ℝ n → Prop}
    (chunks : List (List ℕ)) (hc : ∀ c < lo.length, c ∈ chunks.flatten)
    (h : ∀ C ∈ chunks, HoldsOnBoxes (C.filterMap (lo[·]?)) (C.filterMap (hi[·]?)) fun i z => Q
        (C.getD i 0) z)
    (hr : ∀ C ∈ chunks, ∀ c ∈ C, c < lo.length ∧ c < hi.length) : -- --- CONCL ---
    HoldsOnBoxes lo hi Q := by -- --- PROOF ---
  intro c l u hl hu z hz
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨C, hC, hcC⟩ := List.mem_flatten.mp (hc c hlt)
  obtain ⟨i, hi', hi''⟩ := List.getElem_of_mem hcC
  -- an entry of a chunk's boxes is the one of its case
  have fm : ∀ (L : List (Vec 𝕋 n)) (D : List ℕ), (∀ c ∈ D, c < L.length) →
      ∀ i : ℕ, (D.filterMap (L[·]?))[i]? = (D[i]?).bind (L[·]?) := by
    intro L D
    induction D with
    | nil => simp
    | cons d D ih =>
      intro hD i
      have hd : L[d]? = some (L[d]'(hD d List.mem_cons_self)) :=
        List.getElem?_eq_getElem _
      rw [List.filterMap_cons, hd]
      cases i with
      | zero => simp [hd]
      | succ i => simpa using ih (fun c hc => hD c (List.mem_cons_of_mem _ hc)) i
  have hCi : C[i]? = some c := by rw [List.getElem?_eq_getElem hi', hi'']
  have := h C hC i l u (by rw [fm lo C fun c hc => (hr C hC c hc).1, hCi]; exact hl)
    (by rw [fm hi C fun c hc => (hr C hC c hc).2, hCi]; exact hu) z hz
  dsimp only at this
  rwa [List.getD_eq_getElem?_getD, hCi] at this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
