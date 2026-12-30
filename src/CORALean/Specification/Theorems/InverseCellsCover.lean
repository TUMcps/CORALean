module

public import CORALean.Specification.Operations.InverseCells
public import CORALean.Specification.Theorems.FarkasEmptySound

@[expose] public section

/-!
# The cells cover the complement of the union

A point that lies beyond some halfspace of every set, by `eps`, lies in a returned cell: no cell
dropped as empty held it. And every returned cell takes the opposite of a halfspace of every set.

## Inputs
* `eps` – how far the opposite halfspace is moved
* `sets` – the rows of each set

## Hypotheses
* none

## Conclusion
* every point beyond all sets lies in a cell, and every cell is beyond every set
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A certified system has no point. -/
private theorem aux_certified_false (rows : List ((Fin n → 𝕋) × 𝕋)) (x : Fin n → ℝ)
    (hx : ∀ r ∈ rows, ∑ i, toReal (r.1 i) * x i ≤ toReal r.2) : -- --- CONCL ---
    step_certified rows = false := by -- --- PROOF ---
  rw [Bool.eq_false_iff]
  intro h
  simp only [step_certified, List.any_eq_true, Option.any_eq_true] at h
  obtain ⟨-, -, S, -, y, -, hy⟩ := h
  refine farkasEmpty_sound _ y hy x fun r hr => hx r ?_
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.1 hr
  exact List.mem_of_getElem? hk

omit [ToRat 𝕋] in
/-- The opposite halfspace holds beyond the halfspace by `eps`. -/
private theorem aux_beyond (eps : 𝕋) (r : (Fin n → 𝕋) × 𝕋) (x : Fin n → ℝ)
    (h : toReal r.2 + toReal eps ≤ ∑ i, toReal (r.1 i) * x i) :
    ∑ i, toReal ((step_opposite eps r).1 i) * x i ≤
      toReal (step_opposite eps r).2 := by
  simp only [step_opposite, Pi.neg_apply, toReal_neg', neg_mul, Finset.sum_neg_distrib]
  have := sub_le_subUp (neg r.2) eps
  rw [toReal_neg] at this
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

/-- The cells cover the points beyond all sets, and each cell is beyond every set. -/
theorem Specification.inverseCells_cover (eps : 𝕋)
    (sets : List (List ((Fin n → 𝕋) × 𝕋))) : -- --- CONCL ---
    (∀ x : Fin n → ℝ,
      (∀ S ∈ sets, ∃ r ∈ S, toReal r.2 + toReal eps ≤ ∑ i, toReal (r.1 i) * x i) →
      ∃ cell ∈ Specification.inverseCells eps sets,
        ∀ r ∈ cell, ∑ i, toReal (r.1 i) * x i ≤ toReal r.2) ∧
    (∀ cell ∈ Specification.inverseCells eps sets,
      ∀ S ∈ sets, ∃ r ∈ S, step_opposite eps r ∈ cell) := by -- --- PROOF ---
  unfold Specification.inverseCells
  set step := fun (cells : List (List ((Fin n → 𝕋) × 𝕋))) (S : List ((Fin n → 𝕋) × 𝕋)) =>
    cells.flatMap fun cell => S.filterMap fun r =>
      let next := cell ++ [step_opposite eps r]
      if step_certified next then none else some next with hstep
  -- a cell that holds `x` has a successor that holds `x`, for every further set
  have cover : ∀ (x : Fin n → ℝ) (l : List (List ((Fin n → 𝕋) × 𝕋))) cells,
      (∀ S ∈ l, ∃ r ∈ S, toReal r.2 + toReal eps ≤ ∑ i, toReal (r.1 i) * x i) →
      (∃ c ∈ cells, ∀ r ∈ c, ∑ i, toReal (r.1 i) * x i ≤ toReal r.2) →
      ∃ c ∈ l.foldl step cells, ∀ r ∈ c, ∑ i, toReal (r.1 i) * x i ≤ toReal r.2 := by
    intro x l
    induction l with
    | nil => exact fun _ _ h => h
    | cons S l ih =>
      intro cells hl ⟨c, hc, hx⟩
      obtain ⟨r, hr, hb⟩ := hl S (by simp)
      refine ih _ (fun T hT => hl T (by simp [hT])) ?_
      have hn : ∀ q ∈ c ++ [step_opposite eps r],
          ∑ i, toReal (q.1 i) * x i ≤ toReal q.2 := by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hx q hq
        · rw [List.mem_singleton.1 hq]
          exact aux_beyond eps r x hb
      refine ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_filterMap.2 ⟨r, hr, ?_⟩⟩, hn⟩
      simp [aux_certified_false _ x hn]
  -- every cell extends an earlier one and takes one halfspace of each set
  have keep : ∀ (l : List (List ((Fin n → 𝕋) × 𝕋))) cells, ∀ d ∈ l.foldl step cells,
      (∃ c ∈ cells, ∀ q ∈ c, q ∈ d) ∧ ∀ S ∈ l, ∃ r ∈ S, step_opposite eps r ∈ d := by
    intro l
    induction l with
    | nil => exact fun _ d hd => ⟨⟨d, hd, fun _ h => h⟩, by simp⟩
    | cons S l ih =>
      intro cells d hd
      obtain ⟨⟨c', hc', hsub⟩, hrest⟩ := ih _ d hd
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hc'
      obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 h
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨⟨c, hc, fun q hq => hsub q (List.mem_append_left _ hq)⟩, fun T hT => ?_⟩
      rcases List.mem_cons.1 hT with rfl | hT
      · exact ⟨r, hr, hsub _ (by simp)⟩
      · exact hrest T hT
  exact ⟨fun x h => cover x sets _ h ⟨[], by simp, by simp⟩, fun d hd => (keep sets _ d hd).2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
