module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.OrOuter

@[expose] public section

/-!
# `Interval.orList` holds every box

## Inputs
* `J` – first box
* `Is` – other boxes
* `I` – one of the boxes
* `y` – point

## Hypotheses
* `hI` – `I` is one of the boxes
* `hy` – the point lies in it

## Conclusion
* the point lies in the joined box
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A point of one of the boxes lies in the joined box. -/
theorem Interval.mem_orList {J : Interval (Vec 𝕋 n)} {Is : List (Interval (Vec 𝕋 n))}
    {I : Interval (Vec 𝕋 n)} (hI : I ∈ J :: Is) {y : Vec ℝ n} (hy : y ∈ I.toSet) : -- --- CONCL ---
    y ∈ (Interval.orList J Is).toSet := by -- --- PROOF ---
  unfold Interval.orList
  induction Is generalizing J I with
  | nil =>
    obtain rfl := List.mem_singleton.mp hI
    exact hy
  | cons K Is ih =>
    rw [List.foldl_cons]
    -- a point of the first two boxes is in their join
    have hJ : y ∈ J.toSet ∨ y ∈ K.toSet → y ∈ (J.or K).materialise.toSet := fun h => by
      rw [Interval.materialise_eq]; exact Interval.or_outer J K h
    rcases List.mem_cons.mp hI with rfl | hI
    · exact ih List.mem_cons_self (hJ (Or.inl hy))
    · rcases List.mem_cons.mp hI with rfl | hI
      · exact ih List.mem_cons_self (hJ (Or.inr hy))
      · exact ih (List.mem_cons_of_mem _ hI) hy

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
