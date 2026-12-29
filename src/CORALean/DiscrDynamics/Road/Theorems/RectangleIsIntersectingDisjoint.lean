module

public import CORALean.DiscrDynamics.Road.Operations.RectangleIsIntersecting
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Rectangles that are reported apart are disjoint

At `ℝ`, if `Road.rectangleIsIntersecting` answers `false`, the convex hulls of the corners, the
rectangles, have no point in common.

## Inputs
* `a` – first rectangle as (width, height, orientation, x, y)
* `b` – second rectangle

## Hypotheses
* `h` – the answer is `false`

## Conclusion
* the two rectangles are disjoint
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.rectangleIsIntersecting_disjoint (a b : ℝ × ℝ × ℝ × ℝ × ℝ)
    (h : Road.rectangleIsIntersecting Real.cos Real.sin Real.pi a b = false) : -- --- CONCL ---
    let corner := fun (r : ℝ × ℝ × ℝ × ℝ × ℝ) (l : ℝ × ℝ) =>
      (Real.cos r.2.2.1 * l.1 - Real.sin r.2.2.1 * l.2 + r.2.2.2.1,
        Real.sin r.2.2.1 * l.1 + Real.cos r.2.2.1 * l.2 + r.2.2.2.2)
    let rectangle := fun r : ℝ × ℝ × ℝ × ℝ × ℝ => convexHull ℝ (corner r ''
      {(r.1 / 2, r.2.1 / 2), (r.1 / 2, -(r.2.1 / 2)), (-(r.1 / 2), -(r.2.1 / 2)),
        (-(r.1 / 2), r.2.1 / 2)})
    Disjoint (rectangle a) (rectangle b) := by -- --- PROOF ---
  intro corner rectangle
  -- the corners of the run are the corners of the rectangle
  have hc : ∀ r : ℝ × ℝ × ℝ × ℝ × ℝ,
      [(FloatOps.half r.1, FloatOps.half r.2.1), (FloatOps.half r.1, neg (FloatOps.half r.2.1)),
        (neg (FloatOps.half r.1), neg (FloatOps.half r.2.1)),
        (neg (FloatOps.half r.1), FloatOps.half r.2.1)].map (fun l =>
          (addUp (addUp (mulUp (Real.cos r.2.2.1) l.1) (neg (mulUp (Real.sin r.2.2.1) l.2)))
              r.2.2.2.1,
            addUp (addUp (mulUp (Real.sin r.2.2.1) l.1) (mulUp (Real.cos r.2.2.1) l.2))
              r.2.2.2.2)) =
      [(r.1 / 2, r.2.1 / 2), (r.1 / 2, -(r.2.1 / 2)), (-(r.1 / 2), -(r.2.1 / 2)),
        (-(r.1 / 2), r.2.1 / 2)].map (corner r) := by
    intro r
    refine List.map_congr_left fun l _ => ?_
    change (Real.cos r.2.2.1 * l.1 + -(Real.sin r.2.2.1 * l.2) + r.2.2.2.1, _) = _
    rw [← sub_eq_add_neg]
    rfl
  -- an axis separates the corners
  unfold Road.rectangleIsIntersecting at h
  rw [Bool.not_eq_false', List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  simp only [hc, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at hd
  -- and so separates their convex hulls
  set f : ℝ × ℝ →ₗ[ℝ] ℝ := d.1 • LinearMap.fst ℝ ℝ ℝ + d.2 • LinearMap.snd ℝ ℝ ℝ with hf
  have sep : ∀ s t : Set (ℝ × ℝ), (∀ x ∈ s, ∀ y ∈ t, f x < f y) →
      Disjoint (convexHull ℝ s) (convexHull ℝ t) := by
    intro s t hst
    have h1 : ∀ x ∈ s, convexHull ℝ t ⊆ {y | f x < f y} := fun x hx =>
      convexHull_min (fun y hy => hst x hx y hy) (convex_halfSpace_gt f.isLinear _)
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h2 : convexHull ℝ s ⊆ {x | f x < f z} :=
      convexHull_min (fun x hx => h1 x hx hz') (convex_halfSpace_lt f.isLinear _)
    exact lt_irrefl (f z) (h2 hz)
  -- the rectangle is the hull of the listed corners
  have img : ∀ r : ℝ × ℝ × ℝ × ℝ × ℝ, rectangle r = convexHull ℝ {x | x ∈
      [(r.1 / 2, r.2.1 / 2), (r.1 / 2, -(r.2.1 / 2)), (-(r.1 / 2), -(r.2.1 / 2)),
        (-(r.1 / 2), r.2.1 / 2)].map (corner r)} := by
    intro r
    refine congrArg (convexHull ℝ) (Set.ext fun x => ?_)
    simp [eq_comm]
  have run : ∀ p q : List (ℝ × ℝ),
      (∀ x ∈ p, ∀ y ∈ q, le (addUp (mulUp d.1 y.1) (mulUp d.2 y.2))
        (addUp (mulUp d.1 x.1) (mulUp d.2 x.2)) = false) →
      Disjoint (convexHull ℝ {x | x ∈ p}) (convexHull ℝ {x | x ∈ q}) := by
    intro p q hpq
    refine sep _ _ fun x hx y hy => ?_
    exact not_le.1 (of_decide_eq_false (hpq x hx y hy))
  rw [img a, img b]
  rcases hd with hd | hd
  · exact run _ _ hd
  · exact (run _ _ hd).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
