module

public import CORALean.ContSet.Interval.Float.Theorems.AbsLeMagnitude
public import CORALean.ContSet.Polygon.Float.Operations.HausdorffDist
public import CORALean.ContSet.Polygon.Float.Theorems.PieceHoldsSound
public import CORALean.ContSet.SetUnion.Theorems.Basic
public import CORALean.ContSet.VPolytope.Float.Theorems.Basic
public import CORALean.Global.EuclideanHausdorffDist

@[expose] public section

/-!
# `Polygon.hausdorffDist` is at least the Hausdorff distance

For any tolerance and any number of cells: every point of one polygon has a point of the other
within the value, so the value bounds their Hausdorff distance in the Euclidean norm. A point of a
cell is a convex combination of its vertices, and the same combination of their nearest points lies
in the piece; a half of a cell holds the points nearer to the end it keeps.

## Inputs
* `tol` – width of the bounds at which a cell is not cut any more
* `fuel` – number of cells at most, for each direction
* `P` – polygon
* `Q` – polygon

## Hypotheses
* none

## Conclusion
* the Hausdorff distance is at most the value, if there is one
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

-- The least and the largest of a list ------------------------------------------------------------

/-- The least value is one of the list. -/
private lemma aux_min {l : List (Option 𝕋)} {r : 𝕋} (h : Polygon.step_hausdorffMin l = some r)
    : -- --- CONCL ---
    ∃ d, some d ∈ l ∧ toReal d = toReal r := by -- --- PROOF ---
  induction l generalizing r with
  | nil => simp [Polygon.step_hausdorffMin] at h
  | cons o l ih =>
    cases o with
    | none =>
      obtain ⟨d, hd, he⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, he⟩
    | some a =>
      simp only [Polygon.step_hausdorffMin] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact ⟨a, by simp, rfl⟩
      · rename_i b hb
        obtain rfl := Option.some.inj h
        obtain ⟨d, hd, he⟩ := ih hb
        rw [toReal_minimum]
        rcases le_total (toReal a) (toReal b) with hab | hab
        · exact ⟨a, by simp, (min_eq_left hab).symm⟩
        · exact ⟨d, List.mem_cons_of_mem _ hd, by rw [min_eq_right hab, he]⟩

/-- The largest value bounds every one of the list, and all of them are there. -/
private lemma aux_max {l : List (Option 𝕋)} {r : 𝕋} (h : Polygon.step_hausdorffMax l = some r)
    : -- --- CONCL ---
    0 ≤ toReal r ∧ ∀ o ∈ l, ∃ d, o = some d ∧ toReal d ≤ toReal r := by -- --- PROOF ---
  induction l generalizing r with
  | nil =>
    obtain rfl := Option.some.inj h
    simp [toReal_zero]
  | cons o l ih =>
    obtain ⟨a, rfl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h0, hl⟩ := ih hb
    rw [toReal_maximum]
    refine ⟨le_max_of_le_right h0, fun o ho => ?_⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨a, rfl, le_max_left _ _⟩
    · obtain ⟨d, rfl, hd⟩ := hl o ho
      exact ⟨d, rfl, le_max_of_le_right hd⟩


-- One point ---------------------------------------------------------------------------------------

/-- Some point of the segment is within the value of a segment. -/
private lemma aux_segment (x a b : Vec 𝕋 2) : -- --- CONCL ---
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
    ‖toRealVec x - ((1 - t) • toRealVec a + t • toRealVec b)‖₂ ≤
      toReal (Polygon.step_hausdorffSegment x a b) := by -- --- PROOF ---
  simp only [Polygon.step_hausdorffSegment]
  generalize ht : (if ltStrict (zero : 𝕋) _ then _ else _ : 𝕋) = t
  -- the parameter is clamped, whatever was divided
  have ht01 : toReal t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← ht]
    split_ifs
    · rw [toReal_minimum, toReal_maximum, toReal_one, toReal_zero]
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · rw [toReal_zero]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨toReal t, ht01, norm₂_le_normUp 64 fun i => ?_⟩
  rw [Interval.materialise_eq]
  refine le_trans ?_ (le_abs_self _)
  refine Interval.abs_le_magnitude (b := toRealVec x - _) (fun i => ⟨?_, ?_⟩) i
  · -- the lower ends
    have h1 := subDown_le_sub (x i) (addUp (a i) (mulUp t (subUp (b i) (a i))))
    have h2 := add_le_addUp (a i) (mulUp t (subUp (b i) (a i)))
    have h3 := mul_le_mulUp t (subUp (b i) (a i))
    have h4 := mul_le_mul_of_nonneg_left (sub_le_subUp (b i) (a i)) ht01.1
    refine le_trans h1 ?_
    change _ ≤ toReal (x i) - ((1 - toReal t) * toReal (a i) + toReal t * toReal (b i))
    linarith
  · -- the upper ends
    have h1 := sub_le_subUp (x i) (addDown (a i) (mulDown t (subDown (b i) (a i))))
    have h2 := addDown_le_add (a i) (mulDown t (subDown (b i) (a i)))
    have h3 := mulDown_le_mul t (subDown (b i) (a i))
    have h4 := mul_le_mul_of_nonneg_left (subDown_le_sub (b i) (a i)) ht01.1
    refine le_trans ?_ h1
    change toReal (x i) - ((1 - toReal t) * toReal (a i) + toReal t * toReal (b i)) ≤ _
    linarith

/-- Some point of the hull of the vertices is within the value of a point. -/
private lemma aux_point {q : VPolytope (Vec 𝕋 2)} {x : Vec 𝕋 2} {d : 𝕋}
    (h : Polygon.step_hausdorffPoint q x = some d) : -- --- CONCL ---
    ∃ y ∈ nominalSet q, ‖toRealVec x - y‖₂ ≤ toReal d := by -- --- PROOF ---
  unfold Polygon.step_hausdorffPoint at h
  split_ifs at h with hin
  · obtain rfl := Option.some.inj h
    exact ⟨_, Polygon.pieceHolds_sound hin, by rw [sub_self, norm₂_zero, toReal_zero]⟩
  · obtain ⟨e, he, hed⟩ := aux_min h
    simp only [List.mem_flatMap, List.mem_map, Option.some.injEq] at he
    obtain ⟨a, -, b, -, rfl⟩ := he
    obtain ⟨t, ht, hle⟩ := aux_segment x (q.V a) (q.V b)
    refine ⟨_, ?_, hed ▸ hle⟩
    -- a segment between two vertices is in the hull
    exact Real.VPolytope.convex_toSet (nominal q) (Real.VPolytope.vertex_mem (nominal q) a)
      (Real.VPolytope.vertex_mem (nominal q) b) (by linarith [ht.2]) ht.1 (by ring)


-- One cell ----------------------------------------------------------------------------------------

/-- The upper bound of a cell holds for each of its points. -/
private lemma aux_bounds {Q : List (VPolytope (Vec 𝕋 2))} {c : VPolytope (Vec 𝕋 2)} {b : 𝕋 × 𝕋}
    (h : Polygon.step_hausdorffBounds Q c = some b) {x : Vec ℝ 2} (hx : x ∈ c.toSet)
    : -- --- CONCL ---
    ∃ q ∈ Q, ∃ y ∈ nominalSet q, ‖x - y‖₂ ≤ toReal b.2 := by -- --- PROOF ---
  simp only [Polygon.step_hausdorffBounds] at h
  obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  -- one piece has all vertices of the cell within `r`
  obtain ⟨d, hd, hdr⟩ := aux_min hr
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hd
  obtain ⟨q, hq, hd⟩ := hd
  have hv : ∀ v : Fin c.k, ∃ y ∈ nominalSet q, ‖toRealVec (c.V v) - y‖₂ ≤ toReal r := by
    intro v
    obtain ⟨e, he, hle⟩ := (aux_max hd).2 _ (List.mem_map_of_mem (List.mem_finRange v))
    obtain ⟨y, hy, hxy⟩ := aux_point he
    exact ⟨y, hy, hxy.trans (hdr ▸ hle)⟩
  choose y hy hxy using hv
  -- the same combination of the nearest points
  obtain ⟨z, ⟨w, hw0, hw1, rfl⟩, e, he, rfl⟩ := hx
  refine ⟨q, hq, ∑ v, w v • y v, (Real.VPolytope.convex_toSet (nominal q)).sum_mem
    (fun v _ => hw0 v) hw1 (fun v _ => hy v), ?_⟩
  have hsplit : (∑ v, w v • (nominal c).V v) + e - ∑ v, w v • y v =
      (∑ v, w v • ((nominal c).V v - y v)) + e := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  change ‖(∑ v, w v • (nominal c).V v) + e - ∑ v, w v • y v‖₂ ≤ _
  rw [hsplit]
  refine (norm₂_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (add_le_addUp _ _))
  · refine (norm₂_sum_le _ _).trans ?_
    calc ∑ v, ‖w v • ((nominal c).V v - y v)‖₂ ≤ ∑ v, w v * toReal r :=
          Finset.sum_le_sum fun v _ => by
            rw [norm₂_smul, abs_of_nonneg (hw0 v)]
            exact mul_le_mul_of_nonneg_left (hxy v) (hw0 v)
      _ = toReal r := by rw [← Finset.sum_mul, hw1, one_mul]
  · exact norm₂_le_normUp 64 fun i => (Interval.abs_le_magnitude he i).trans (le_abs_self _)

/-- A point with at least the weight at `a` that it has at `b` is in the half that keeps `a`. -/
private lemma aux_half (c : VPolytope (Vec 𝕋 2)) {a b : Fin c.k} (hab : a ≠ b) {w : Fin c.k → ℝ}
    (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) (hle : w b ≤ w a) {e : Vec ℝ 2}
    (he : e ∈ c.I_error.toSet) : -- --- CONCL ---
    (∑ v, w v • toRealVec (c.V v)) + e ∈ (Polygon.step_hausdorffHalf c a b).toSet
      := by -- --- PROOF ---
  set m : Vec 𝕋 2 := fun i => half (addDown (c.V a i) (c.V b i)) with hm
  -- the rounding of the middle, and the new weights
  let g : Vec ℝ 2 := fun i => (toReal (c.V a i) + toReal (c.V b i)) / 2 - toReal (m i)
  let w' : Fin c.k → ℝ := Function.update (Function.update w a (w a - w b)) b (2 * w b)
  have hsum : ∀ f : Fin c.k → ℝ → ℝ, ∑ v, f v (w' v) =
      (∑ v, f v (w v)) + (f a (w a - w b) - f a (w a)) + (f b (2 * w b) - f b (w b)) := by
    intro f
    have hd : ∀ v, f v (w' v) = f v (w v) + (if v = a then f a (w a - w b) - f a (w a) else 0) +
        (if v = b then f b (2 * w b) - f b (w b) else 0) := by
      intro v
      by_cases hvb : v = b
      · subst hvb; simp [w', hab.symm]
      · by_cases hva : v = a
        · subst hva; simp [w', hab]
        · simp [w', hva, hvb]
    simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the half as a polytope with one vertex replaced
  have hb1 : 2 * w b ≤ 1 := by
    have := Finset.add_le_sum (fun v _ => hw0 v) (Finset.mem_univ a) (Finset.mem_univ b) hab
    linarith
  have hset : (Polygon.step_hausdorffHalf c a b).toSet =
      VPolytope.toSet ⟨c.k, Function.update c.V b m, ⟨c.I_error.inf, fun i =>
        addUp (c.I_error.sup i) (subUp (half (addUp (c.V a i) (c.V b i))) (m i))⟩⟩ := by
    rw [Polygon.step_hausdorffHalf, VPolytope.materialise_eq]
  rw [hset]
  refine ⟨∑ v, w' v • toRealVec (Function.update c.V b m v), ⟨w', fun v => ?_, ?_, rfl⟩,
    e + (2 * w b) • g, fun i => ?_, ?_⟩
  · -- the weights are nonnegative
    simp only [w', Function.update_apply]
    split_ifs
    · linarith [hw0 b]
    · linarith
    · exact hw0 v
  · -- they add up to one
    refine (hsum fun _ x => x).trans ?_
    rw [hw1]
    ring
  · -- the box holds the rounding
    have h1 := he i
    have h2 := addDown_le_add (c.V a i) (c.V b i)
    have h3 := add_le_addUp (c.V a i) (c.V b i)
    have h4 := sub_le_subUp (half (addUp (c.V a i) (c.V b i))) (m i)
    have h5 := add_le_addUp (c.I_error.sup i) (subUp (half (addUp (c.V a i) (c.V b i))) (m i))
    have hmi : toReal (m i) = toReal (addDown (c.V a i) (c.V b i)) / 2 := toReal_half _
    rw [toReal_half] at h4
    have hg0 : 0 ≤ g i := by simp only [g]; linarith
    have hg1 : 2 * w b * g i ≤ g i := by nlinarith
    have hg2 : 0 ≤ 2 * w b * g i := mul_nonneg (by linarith [hw0 b]) hg0
    have hgle : g i ≤ toReal (subUp (half (addUp (c.V a i) (c.V b i))) (m i)) := by
      simp only [g]; linarith
    refine ⟨?_, le_trans (add_le_add h1.2 (hg1.trans hgle)) h5⟩
    change toReal (c.I_error.inf i) ≤ e i + 2 * w b * g i
    linarith [h1.1, show toReal (c.I_error.inf i) ≤ e i from h1.1]
  · -- the combination is the point
    funext i
    have hu : ∀ v, w' v * toReal (Function.update c.V b m v i) =
        w' v * toReal (c.V v i) + (if v = b then 2 * w b * (toReal (m i) - toReal (c.V b i)) else 0)
        := by
      intro v
      by_cases hvb : v = b
      · subst hvb; simp [w']; ring
      · simp [hvb]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealVec, hu,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsum fun v x => x * toReal (c.V v i)]
    simp only [g]
    ring

/-- The two halves cover the cell. -/
private lemma aux_cut (c : VPolytope (Vec 𝕋 2)) {a b : Fin c.k} (hab : a ≠ b) {x : Vec ℝ 2}
    (hx : x ∈ c.toSet) : x ∈ (Polygon.step_hausdorffHalf c a b).toSet ∨
      x ∈ (Polygon.step_hausdorffHalf c b a).toSet := by
  obtain ⟨z, ⟨w, hw0, hw1, rfl⟩, e, he, rfl⟩ := hx
  rcases le_total (w b) (w a) with h | h
  · exact Or.inl (aux_half c hab hw0 hw1 h he)
  · exact Or.inr (aux_half c hab.symm hw0 hw1 h he)


-- All cells ---------------------------------------------------------------------------------------

/-- The value of the loop is at least `high`, and every point of a cell has a point of `Q` within
it. -/
private lemma aux_loop {tol : 𝕋} {Q : List (VPolytope (Vec 𝕋 2))} {fuel : ℕ}
    {cs : List (VPolytope (Vec 𝕋 2))} {low high r : 𝕋}
    (h : Polygon.step_hausdorffLoop tol Q fuel cs low high = some r) : -- --- CONCL ---
    toReal high ≤ toReal r ∧ ∀ c ∈ cs, ∀ x ∈ c.toSet, ∃ q ∈ Q, ∃ y ∈ nominalSet q,
      ‖x - y‖₂ ≤ toReal r := by -- --- PROOF ---
  -- a cell that is done
  have hdone : ∀ {c : VPolytope (Vec 𝕋 2)} {cs : List (VPolytope (Vec 𝕋 2))} {high : 𝕋}
      {b : 𝕋 × 𝕋}, Polygon.step_hausdorffBounds Q c = some b →
      (toReal (maximum high b.2) ≤ toReal r ∧ ∀ c ∈ cs, ∀ x ∈ c.toSet, ∃ q ∈ Q,
        ∃ y ∈ nominalSet q, ‖x - y‖₂ ≤ toReal r) →
      toReal high ≤ toReal r ∧ ∀ c' ∈ c :: cs, ∀ x ∈ c'.toSet, ∃ q ∈ Q, ∃ y ∈ nominalSet q,
        ‖x - y‖₂ ≤ toReal r := by
    intro c cs high b hb ⟨hmax, hcs⟩
    rw [toReal_maximum] at hmax
    refine ⟨(le_max_left _ _).trans hmax, fun c' hc' x hx => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · obtain ⟨q, hq, y, hy, hle⟩ := aux_bounds hb hx
      exact ⟨q, hq, y, hy, hle.trans ((le_max_right _ _).trans hmax)⟩
    · exact hcs c' hc' x hx
  -- the cells that are left count with their bounds
  induction fuel generalizing cs low high with
  | zero =>
    cases cs with
    | nil =>
      simp only [Polygon.step_hausdorffLoop, Option.some.injEq] at h
      exact ⟨h ▸ le_rfl, by simp⟩
    | cons c cs =>
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [toReal_maximum]
      refine ⟨le_max_left _ _, fun c' hc' x hx => ?_⟩
      obtain ⟨d, hd, hdm⟩ := (aux_max hm).2 _ (List.mem_map_of_mem hc')
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨q, hq, y, hy, hle⟩ := aux_bounds hb hx
      exact ⟨q, hq, y, hy, (hle.trans hdm).trans (le_max_right _ _)⟩
  -- the first cell is done, or cut
  | succ f ih =>
    cases cs with
    | nil =>
      simp only [Polygon.step_hausdorffLoop, Option.some.injEq] at h
      exact ⟨h ▸ le_rfl, by simp⟩
    | cons c cs =>
      simp only [Polygon.step_hausdorffLoop] at h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hle
      · exact hdone hb (ih h)
      split at h
      · exact hdone hb (ih h)
      · rename_i i j _
        split_ifs at h with hij
        · exact hdone hb (ih h)
        -- the cell is covered by its halves
        obtain ⟨hhigh, hcs⟩ := ih h
        refine ⟨hhigh, fun c' hc' x hx => ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · rcases aux_cut c' hij hx with hx | hx
          · exact hcs _ (by simp) x hx
          · exact hcs _ (by simp) x hx
        · exact hcs c' (by simp [hc']) x hx


-- =======================================  MAIN THEOREM  ======================================= --

theorem Polygon.hausdorffDist_ge (tol : 𝕋) (fuel : ℕ) (P Q : Polygon 𝕋) : -- --- CONCL ---
    ∀ r ∈ Polygon.hausdorffDist tol fuel P Q,
      hausdorffDist₂ (ContSetLike.toSet P) (ContSetLike.toSet Q) ≤ toReal r := by -- --- PROOF ---
  intro r hr
  simp only [Polygon.hausdorffDist] at hr
  obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨ha0, ha⟩ := aux_loop ha
  obtain ⟨hb0, hb⟩ := aux_loop hb
  rw [toReal_zero] at ha0
  rw [toReal_maximum]
  -- the hull of a piece that is used is in its polygon
  have hin : ∀ (R : Polygon 𝕋) (q : VPolytope (Vec 𝕋 2)), q ∈ (R.sets.filter fun p =>
      (List.finRange 2).all fun i => le (p.I_error.inf i) zero && le zero (p.I_error.sup i)) →
      ∀ y ∈ nominalSet q, y ∈ ContSetLike.toSet R := by
    intro R q hq y hy
    obtain ⟨hq, hbox⟩ := List.mem_filter.mp hq
    refine SetUnion.mem_toSet.mpr ⟨q, hq, y, hy, 0, fun i => ?_, add_zero y⟩
    have := (List.all_eq_true.mp hbox) i (List.mem_finRange i)
    rw [Bool.and_eq_true] at this
    exact ⟨(toReal_le_of_le this.1).trans_eq toReal_zero,
      toReal_zero.symm.trans_le (toReal_le_of_le this.2)⟩
  refine hausdorffDist₂_le_of_mem_dist (ha0.trans (le_max_left _ _)) (fun x hx => ?_)
    (fun x hx => ?_)
  · obtain ⟨c, hc, hxc⟩ := SetUnion.mem_toSet.mp hx
    obtain ⟨q, hq, y, hy, hle⟩ := ha c hc x hxc
    exact ⟨y, hin Q q hq y hy, hle.trans (le_max_left _ _)⟩
  · obtain ⟨c, hc, hxc⟩ := SetUnion.mem_toSet.mp hx
    obtain ⟨q, hq, y, hy, hle⟩ := hb c hc x hxc
    exact ⟨y, hin P q hq y hy, hle.trans (le_max_right _ _)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
