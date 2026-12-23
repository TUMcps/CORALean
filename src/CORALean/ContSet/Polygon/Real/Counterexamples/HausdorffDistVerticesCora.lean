module

public import CORALean.ContSet.Polygon.Real.Operations.Vertices
public import CORALean.ContSet.Polygon.Real.Theorems.IsCompact
public import CORALean.ContSet.SetUnion.Theorems.Basic
public import CORALean.Global.EuclideanHausdorffDist

@[expose] public section

/-!
# The largest distance of a vertex is not the Hausdorff distance of two polygons

CORA's `polygon/hausdorffDist` for two polygons takes the largest distance of a vertex of one to
the other, over the vertices of both. That is exact where the other polygon is convex, since the
distance to a convex set is a convex function. For the strip `[0, 4] × [0, 1]` and the union of its
two ends `[0, 1]²` and `[3, 4] × [0, 1]` every vertex of one is in the other, so the value is `0`,
but `(2, 0)` is `1` away from the ends. CORA measures to the boundary of the polygon, where all
these vertices lie too, so its value is `0` as well. `Float.Polygon.hausdorffDist` is an upper
bound for any two polygons.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* two polygons with the value `0` whose Hausdorff distance is at least `1`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- The model: what the polygon–polygon branch computes over the vertices, kept only to be refuted.
/-- The largest distance of a vertex of `P` to `Q` and of a vertex of `Q` to `P`. -/
noncomputable def Polygon.hausdorffDistVerticesCora (P Q : Polygon) : ℝ :=
  let dist := fun (R : Polygon) (v : Vec ℝ 2) =>
    Metric.infDist (toEuclidean v) (toEuclidean '' ContSetLike.toSet R)
  ((P.vertices.map (dist Q)) ++ (Q.vertices.map (dist P))).foldl max 0


-- =======================================  MAIN THEOREM  ======================================= --

theorem Polygon.hausdorffDistVerticesCora_counterexample : -- --- CONCL ---
    ∃ P Q : Polygon, P.hausdorffDistVerticesCora Q = 0 ∧
      1 ≤ hausdorffDist₂ (ContSetLike.toSet P) (ContSetLike.toSet Q) := by -- --- PROOF ---
  -- the strip and its two ends
  let strip : VPolytope (Vec ℝ 2) := ⟨4, ![![0, 0], ![4, 0], ![0, 1], ![4, 1]]⟩
  let left : VPolytope (Vec ℝ 2) := ⟨4, ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]⟩
  let right : VPolytope (Vec ℝ 2) := ⟨4, ![![3, 0], ![4, 0], ![3, 1], ![4, 1]]⟩
  let P : Polygon := ⟨[strip]⟩
  let Q : Polygon := ⟨[left, right]⟩
  have hP : ∀ {x}, x ∈ strip.toSet → x ∈ ContSetLike.toSet P := fun h =>
    SetUnion.mem_toSet.mpr ⟨strip, by simp [P], h⟩
  have hl : ∀ {x}, x ∈ left.toSet → x ∈ ContSetLike.toSet Q := fun h =>
    SetUnion.mem_toSet.mpr ⟨left, by simp [Q], h⟩
  have hr : ∀ {x}, x ∈ right.toSet → x ∈ ContSetLike.toSet Q := fun h =>
    SetUnion.mem_toSet.mpr ⟨right, by simp [Q], h⟩
  -- a point of the strip between two of its corners
  have hseg : ∀ (i j : Fin 4) (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      s • strip.V i + t • strip.V j ∈ ContSetLike.toSet P := fun i j s t hs ht h =>
    hP (strip.convex_toSet (strip.vertex_mem i) (strip.vertex_mem j) hs ht h)
  refine ⟨P, Q, ?_, ?_⟩
  · -- every vertex of one is in the other
    have hmem : ∀ (R : Polygon) (v : Vec ℝ 2), v ∈ ContSetLike.toSet R →
        Metric.infDist (toEuclidean v) (toEuclidean '' ContSetLike.toSet R) = 0 := fun R v h =>
      Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ h)
    have hPQ : ∀ v ∈ P.vertices, v ∈ ContSetLike.toSet Q := by
      intro v hv
      simp only [P, Polygon.vertices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_ofFn] at hv
      obtain ⟨i, rfl⟩ := hv
      fin_cases i
      exacts [hl (left.vertex_mem 0), hr (right.vertex_mem 1), hl (left.vertex_mem 2),
        hr (right.vertex_mem 3)]
    have hQP : ∀ v ∈ Q.vertices, v ∈ ContSetLike.toSet P := by
      intro v hv
      simp only [Q, Polygon.vertices, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_ofFn] at hv
      have key : ∀ (i j : Fin 4) (s : ℝ), 0 ≤ s → s ≤ 1 → v = (1 - s) • strip.V i + s • strip.V j →
          v ∈ ContSetLike.toSet P := fun i j s h0 h1 h =>
        h ▸ hseg i j (1 - s) s (by linarith) h0 (by ring)
      -- the eight corners of the ends
      rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      · exact key 0 1 0 (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [left, strip])
      · exact key 0 1 (1 / 4) (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [left, strip])
      · exact key 2 3 0 (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [left, strip])
      · exact key 2 3 (1 / 4) (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [left, strip])
      -- those of the right end
      · exact key 0 1 (3 / 4) (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [right, strip])
      · exact key 0 1 1 (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [right, strip])
      · exact key 2 3 (3 / 4) (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [right, strip])
      · exact key 2 3 1 (by norm_num) (by norm_num) (by
          ext k; fin_cases k <;> simp [right, strip])
    -- so the maximum runs over zeros
    have hzero : ∀ l : List ℝ, (∀ d ∈ l, d = 0) → l.foldl max 0 = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons d l ih =>
        rw [List.foldl_cons, hl d (by simp), max_self]
        exact ih fun d hd => hl d (by simp [hd])
    refine hzero _ fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      exact hmem Q v (hPQ v hv)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      exact hmem P v (hQP v hv)
  · -- the middle of the strip is at least `1` from both ends
    have hmid : (![2, 0] : Vec ℝ 2) ∈ ContSetLike.toSet P := by
      have := hseg 0 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1
      ext k; fin_cases k <;> simp [strip]
      norm_num
    have hne : (ContSetLike.toSet Q).Nonempty := ⟨_, hl (left.vertex_mem 0)⟩
    obtain ⟨y, hy, hle⟩ := hausdorffDist₂_exists_mem_dist_le (Polygon.isCompact_toSet Q) hne
      (Polygon.isCompact_toSet P).isBounded ⟨_, hmid⟩ le_rfl hmid
    rw [show hausdorffDist₂ (ContSetLike.toSet P) (ContSetLike.toSet Q) =
      hausdorffDist₂ (ContSetLike.toSet Q) (ContSetLike.toSet P) from Metric.hausdorffDist_comm]
    refine le_trans ?_ hle
    refine le_trans ?_ (abs_le_norm₂ _ 0)
    -- the first coordinate of a point of an end is at most `1` or at least `3`
    obtain ⟨q, hq, w, hw0, hw1, rfl⟩ := SetUnion.mem_toSet.mp hy
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Fin.sum_univ_four] at hw1
      have h0 := hw0 0; have h1 := hw0 1; have h2 := hw0 2; have h3 := hw0 3
      refine le_trans ?_ (le_abs_self _)
      simp [left, Fin.sum_univ_four] at *
      linarith
    · rw [Fin.sum_univ_four] at hw1
      have h0 := hw0 0; have h1 := hw0 1; have h2 := hw0 2; have h3 := hw0 3
      refine le_trans ?_ (neg_le_abs _)
      simp [right, Fin.sum_univ_four] at *
      linarith

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
