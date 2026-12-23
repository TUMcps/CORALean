module

public import CORALean.Global.LinProg.Certify.Operations.ExtremePointsCertified
public import CORALean.Global.LinProg.Certify.Theorems.InHullCertifiedSound

@[expose] public section

/-!
# Dropping the proved points keeps the hull

A point goes only when it is proved in the hull of the points still kept
(`inHullCertified_sound`), so the hull of the kept points is that of all points at every step.

## Inputs
* `points` – the points
* `kept` – the positions of the kept ones

## Hypotheses
* `h` – `extremePointsCertified` returns `kept`

## Conclusion
* the convex hull of the kept points is that of all points
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The positions flagged in `keep`. -/
private def aux_kept (points : Array (Array 𝕋)) (keep : Array Bool) : Set (Array 𝕋) :=
  {v | ∃ k < points.size, keep.getD k false = true ∧ v = points.getD k #[]}

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- What `othersFloat` holds. -/
private theorem aux_mem_others {points : Array (Array 𝕋)} {keep : Array Bool} {i : ℕ}
    {v : Array 𝕋} (h : v ∈ othersFloat points keep i) : -- --- CONCL ---
    ∃ k < points.size, k ≠ i ∧ keep.getD k false = true ∧
      v = points.getD k #[] := by -- --- PROOF ---
  unfold othersFloat at h
  -- over any list of positions below the size
  have key : ∀ (l : List ℕ) (os : Array (Array 𝕋)), (∀ k ∈ l, k < points.size) →
      (∀ u ∈ os, ∃ k < points.size, k ≠ i ∧ keep.getD k false = true ∧ u = points.getD k #[]) →
      ∀ u ∈ l.foldl (fun os k => if k != i && keep.getD k false then
        os.push (points.getD k #[]) else os) os,
        ∃ k < points.size, k ≠ i ∧ keep.getD k false = true ∧ u = points.getD k #[] := by
    intro l
    induction l with
    | nil => exact fun os _ hos => hos
    | cons k l ih =>
      intro os hl hos
      rw [List.foldl_cons]
      -- the pushed point is one of them
      refine ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) ?_
      split
      · rename_i hk
        rw [Bool.and_eq_true, bne_iff_ne] at hk
        intro u hu
        rcases Array.mem_push.mp hu with hu | rfl
        · exact hos u hu
        · exact ⟨k, hl k List.mem_cons_self, hk.1, hk.2, rfl⟩
      · exact hos
  exact key _ #[] (fun k hk => List.mem_range.mp hk) (fun u hu => absurd hu (by simp)) v h


-- =======================================  MAIN THEOREM  ======================================= --

theorem extremePointsCertified_exact {points : Array (Array 𝕋)} {kept : Array ℕ}
    (h : extremePointsCertified points = .ok kept) : -- --- CONCL ---
    let n := (points.getD 0 #[]).size
    convexHull ℝ (hullPoint n '' {v | ∃ i ∈ kept, v = points.getD i #[]})
      = convexHull ℝ (hullPoint n '' {v | v ∈ points}) := by -- --- PROOF ---
  intro n
  unfold extremePointsCertified at h
  split at h
  · exact absurd h (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
  rename_i hsize
  have hn : ∀ i < points.size, (points.getD i #[]).size = n := fun i hi => by
    simp only [Bool.not_eq_true', Bool.not_eq_false, Array.all_eq_true, beq_iff_eq] at hsize
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
    exact hsize i hi
  -- the hull stays that of all points while the points are tested
  have loop : ∀ (l : List ℕ), (∀ i ∈ l, i < points.size) → ∀ keep keep' : Array Bool,
      l.foldlM (step_testPoint points) keep = .ok keep' →
      convexHull ℝ (hullPoint n '' aux_kept points keep')
        = convexHull ℝ (hullPoint n '' aux_kept points keep) := by
    intro l
    induction l with
    | nil =>
      intro _ keep keep' hk
      obtain rfl : keep = keep' := Except.ok.inj hk
      rfl
    | cons i l ih =>
      intro hl keep keep' hk
      rw [List.foldlM_cons] at hk
      cases hstep : step_testPoint points keep i with
      | error e => rw [hstep] at hk; exact absurd hk (by simp [bind, Except.bind])
      | ok next =>
        rw [hstep] at hk
        rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) next keep' hk]
        -- the test: a point that is not proved stays
        unfold step_testPoint at hstep
        cases hin : inHullCertified (othersFloat points keep i)
            (points.getD i #[]) with
        | error e => simp only [hin] at hstep; exact absurd hstep (by simp [bind, Except.bind])
        | ok b =>
          simp only [hin, bind, Except.bind] at hstep
          cases b with
          | false => obtain rfl : keep = next := Except.ok.inj hstep; rfl
          | true =>
            obtain rfl : keep.set! i false = next := Except.ok.inj hstep
            have hi := hl i List.mem_cons_self
            have hmem := inHullCertified_sound hin
            rw [hn i hi] at hmem
            -- the others are the points kept afterwards
            have hothers : {v | v ∈ othersFloat points keep i}
                ⊆ aux_kept points (keep.set! i false) := fun v hv => by
              obtain ⟨k, hk, hne, hkeep, rfl⟩ := aux_mem_others hv
              refine ⟨k, hk, ?_, rfl⟩
              rw [Array.getD_eq_getD_getElem?] at hkeep ⊢
              rwa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne.symm]
            -- both inclusions: fewer points, and the dropped one is in the hull of the others
            refine Set.Subset.antisymm (convexHull_mono (Set.image_mono ?_))
              (convexHull_min ?_ (convex_convexHull ℝ _))
            · rintro v ⟨k, hk, hkeep, rfl⟩
              refine ⟨k, hk, ?_, rfl⟩
              by_cases hki : i = k
              · subst hki
                rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
                  Array.getElem?_setIfInBounds_self] at hkeep
                split at hkeep <;> exact absurd hkeep (by simp)
              · rwa [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
                  Array.getElem?_setIfInBounds_ne hki, ← Array.getD_eq_getD_getElem?] at hkeep
            -- a point kept before is the dropped one or still kept
            · rintro _ ⟨v, ⟨k, hk, hkeep, rfl⟩, rfl⟩
              by_cases hki : i = k
              · subst hki
                exact convexHull_mono (Set.image_mono hothers) hmem
              · refine subset_convexHull ℝ _ ⟨_, ⟨k, hk, ?_, rfl⟩, rfl⟩
                rwa [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
                  Array.getElem?_setIfInBounds_ne hki, ← Array.getD_eq_getD_getElem?]
  cases hfold : ((List.range points.size).reverse).foldlM (step_testPoint points)
      (Array.replicate points.size true) with
  | error e => simp only [hfold] at h; exact absurd h (by simp [bind, Except.bind])
  | ok keep =>
    simp only [hfold, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hl := loop _ (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)) _ _ hfold
    -- the returned positions are the kept ones, and at first every point is kept
    have h1 : {v | ∃ i ∈ ((List.range points.size).filter fun i => keep.getD i false).toArray,
        v = points.getD i #[]} = aux_kept points keep := by
      ext v
      simp only [List.mem_toArray, List.mem_filter, List.mem_range, Set.mem_setOf_eq, aux_kept,
        and_assoc]
    have h2 : {v | v ∈ points} = aux_kept points (Array.replicate points.size true) := by
      ext v
      constructor
      · intro hv
        obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hv
        exact ⟨k, hk, by simp [Array.getD_eq_getD_getElem?, hk],
          by simp [Array.getD_eq_getD_getElem?, hk]⟩
      · rintro ⟨k, hk, _, rfl⟩
        simp [Array.getD_eq_getD_getElem?, hk]
    rw [h1, h2, hl]

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
