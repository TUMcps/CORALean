module

public import CORALean.NN.Operations.SetBasedNetChunksVerdict
public import CORALean.NN.Theorems.SetBasedNetChunksHolds

@[expose] public section

/-!
# Verified in parts is verified

If the answer of a run in parts is `verified`, every part was, and the parts hold every case: the
claim holds on the box of every case. A part that is missing, or a case in no part, keeps the answer
from being `verified`.

## Inputs
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `Q` – what to hold of a case and an input
* `chunks` – per part its cases and its answer, in their order

## Hypotheses
* `hl` – as many lower as upper ends
* `h` – a part that is `verified` has proven the claim for its cases, renumbered
* `hv` – the answer is `verified`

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ} {α : Type}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.chunksVerdict_verified {lo hi : List (Vec 𝕋 n)}
    (hl : lo.length = hi.length) {Q : ℕ → Vec ℝ n → Prop}
    (chunks : List (List ℕ × CrownBab.Verdict α))
    (h : ∀ c ∈ chunks, c.2 = .verified →
      HoldsOnBoxes (c.1.filterMap (lo[·]?)) (c.1.filterMap (hi[·]?)) fun i z => Q (c.1.getD i 0) z)
    (hv : chunksVerdict lo.length chunks = .verified) : -- --- CONCL ---
    HoldsOnBoxes lo hi Q := by -- --- PROOF ---
  unfold chunksVerdict at hv
  split at hv
  · -- a part that is not verified is not the answer `verified`
    rename_i c hc
    have := List.find?_some hc
    simp [hv] at this
  · rename_i hn
    split_ifs at hv with ht
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.contains_iff_mem, List.mem_range] at ht
    obtain ⟨hr, hc⟩ := ht
    refine holdsOnBoxes_of_chunks (chunks.map (·.1)) (fun i hi => ?_) (fun C hC => ?_)
      fun C hC i hi => ?_
    · obtain ⟨c, hcm, hci⟩ := hc i hi
      exact List.mem_flatten.mpr ⟨c.1, List.mem_map_of_mem hcm, hci⟩
    · obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hC
      refine h c hcm ?_
      have := List.find?_eq_none.1 hn c hcm
      revert this
      cases c.2 <;> simp
    · obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hC
      exact ⟨hr c hcm i hi, hl ▸ hr c hcm i hi⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
