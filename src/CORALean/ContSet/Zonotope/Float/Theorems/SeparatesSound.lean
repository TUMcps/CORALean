module

public import CORALean.ContSet.Zonotope.Float.Operations.Separates
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A `true` from `Zonotope.separates` proves two zonotopes apart

Points `x` of `Z₁` and `x'` of `Z₂` differ by `(c₁ - c₂) + G₁ α - G₂ β + (e₁ - e₂)`. If they were
within the tolerance in every coordinate, `yᵀ(c₂ - c₁)` would be at most the sum of the `|yᵀg|` over
the generators `[G₁ G₂ tol·I]` and of `|yᵢ|` times the radii of the error boxes, which the test
excludes. In particular the sets have no common point.

## Inputs
* `Z₁` – the first zonotope
* `Z₂` – the second zonotope
* `tol` – the tolerance
* `y` – the direction

## Hypotheses
* `h` – test returns true

## Conclusion
* every two points of the sets differ in some coordinate by more than `|tol|`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A sum from the left, rounded up, over terms that bound real ones. -/
private theorem aux_sum_le_foldl {ι : Type} (l : List ι) (f : ι → 𝕋) (r : ι → ℝ)
    (h : ∀ i ∈ l, r i ≤ toReal (f i)) (s : 𝕋) : -- --- CONCL ---
    toReal s + (l.map r).sum ≤ toReal (l.foldl (fun s i => addUp s (f i)) s) := by -- --- PROOF ---
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (addUp s (f j))
    have h2 := add_le_addUp s (f j)
    have h3 := h j List.mem_cons_self
    linarith

/-- The same rounded down. -/
private theorem aux_foldl_le_sum {ι : Type} (l : List ι) (f : ι → 𝕋) (r : ι → ℝ)
    (h : ∀ i ∈ l, toReal (f i) ≤ r i) (s : 𝕋) : -- --- CONCL ---
    toReal (l.foldl (fun s i => addDown s (f i)) s) ≤
      toReal s + (l.map r).sum := by -- --- PROOF ---
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (addDown s (f j))
    have h2 := addDown_le_add s (f j)
    have h3 := h j List.mem_cons_self
    linarith

/-- The distance of the centers is at least the computed one. -/
private theorem aux_centerDistance_le (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) (y : Vec 𝕋 n) : -- --- CONCL ---
    toReal (Zonotope.step_centerDistance Z₁ Z₂ y)
      ≤ ∑ i, toReal (y i) * (toReal (Z₂.c i) - toReal (Z₁.c i)) := by -- --- PROOF ---
  have h := aux_foldl_le_sum (List.finRange n) (fun i => minimum
    (mulDown (y i) (subDown (Z₂.c i) (Z₁.c i))) (mulDown (y i) (subUp (Z₂.c i) (Z₁.c i))))
    (fun i => toReal (y i) * (toReal (Z₂.c i) - toReal (Z₁.c i))) (fun i _ => ?_) zero
  · rwa [toReal_zero, zero_add, ← Fin.sum_univ_def] at h
  -- one coordinate, by the sign of `yᵢ`
  rw [toReal_minimum]
  have hd : toReal (subDown (Z₂.c i) (Z₁.c i)) ≤ toReal (Z₂.c i) - toReal (Z₁.c i) := by
    have := addDown_le_add (Z₂.c i) (neg (Z₁.c i))
    rwa [toReal_neg, ← sub_eq_add_neg] at this
  have hu : toReal (Z₂.c i) - toReal (Z₁.c i) ≤ toReal (subUp (Z₂.c i) (Z₁.c i)) := by
    have := add_le_addUp (Z₂.c i) (neg (Z₁.c i))
    rwa [toReal_neg, ← sub_eq_add_neg] at this
  rcases le_total 0 (toReal (y i)) with hy | hy
  · exact (min_le_left _ _).trans
      ((mulDown_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd hy))
  · exact (min_le_right _ _).trans
      ((mulDown_le_mul _ _).trans (mul_le_mul_of_nonpos_left hu hy))

/-- `|yᵀg|` is at most the computed reach of the generator. -/
private theorem aux_le_generatorReach (y g : Vec 𝕋 n) : -- --- CONCL ---
    |∑ i, toReal (y i) * toReal (g i)| ≤
      toReal (Zonotope.step_generatorReach y g) := by -- --- PROOF ---
  have hlo := aux_foldl_le_sum (List.finRange n) (fun i => mulDown (y i) (g i))
    (fun i => toReal (y i) * toReal (g i)) (fun i _ => mulDown_le_mul _ _) zero
  have hhi := aux_sum_le_foldl (List.finRange n) (fun i => mulUp (y i) (g i))
    (fun i => toReal (y i) * toReal (g i)) (fun i _ => mul_le_mulUp _ _) zero
  rw [toReal_zero, zero_add, ← Fin.sum_univ_def] at hlo hhi
  rw [Zonotope.step_generatorReach, toReal_maximum, toReal_neg, abs_le]
  exact ⟨neg_le.1 ((neg_le_neg hlo).trans (le_max_left _ _)), hhi.trans (le_max_right _ _)⟩

/-- A point of a box is at most its radius in magnitude. -/
private theorem aux_abs_le_boxRadius {I : Interval (Vec 𝕋 n)} {e : Vec ℝ n} (he : e ∈ I.toSet)
    (i : Fin n) : |e i| ≤ toReal (Zonotope.step_boxRadius I i) := by
  have h1 : toReal (I.inf i) ≤ e i := (he i).1
  have h2 : e i ≤ toReal (I.sup i) := (he i).2
  rw [Zonotope.step_boxRadius, toReal_maximum, toReal_neg, abs_le]
  exact ⟨neg_le.1 ((neg_le_neg h1).trans (le_max_left _ _)), h2.trans (le_max_right _ _)⟩

/-- A combination of generators along `y` is at most the sum of their reaches. -/
private theorem aux_dot_combination_le {h : ℕ} (y : Vec ℝ n) (G : Fin h → Vec ℝ n) (α : Vec ℝ h)
    (hα : ∀ j, |α j| ≤ 1) : -- --- CONCL ---
    ∑ i, y i * ∑ j, G j i * α j ≤ ∑ j, |∑ i, y i * G j i| := by -- --- PROOF ---
  have hswap : ∑ i, y i * ∑ j, G j i * α j = ∑ j, (∑ i, y i * G j i) * α j := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hα j)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.separates_sound [ToRat 𝕋] {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {tol : 𝕋} {y : Vec 𝕋 n}
    (h : Z₁.separates Z₂ tol y = true) : -- --- CONCL ---
    ∀ x ∈ Z₁.toSet, ∀ x' ∈ Z₂.toSet, ∃ i, |toReal tol| < |x i - x' i| := by -- --- PROOF ---
  intro x hx x' hx'
  by_contra hnear
  push Not at hnear
  obtain ⟨p, hp, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨p', hp', e', he', rfl⟩ := Set.mem_add.mp hx'
  obtain ⟨α, hα, hpe⟩ := Zonotope.mem_nominalSet_iff.mp hp
  obtain ⟨β, hβ, hpe'⟩ := Zonotope.mem_nominalSet_iff.mp hp'
  -- the test, read as reals
  simp only [Zonotope.separates, decide_eq_true_eq] at h
  have h := (Rat.cast_lt (K := ℝ)).2 h
  rw [ToRat.toReal_toRat, ToRat.toReal_toRat] at h
  -- the reach bounds the reaches of all generators and of the boxes
  have hbox := aux_sum_le_foldl (List.finRange n) (fun i => mulUp (absolute (y i))
    (addUp (Zonotope.step_boxRadius Z₁.I_error i) (Zonotope.step_boxRadius Z₂.I_error i)))
    (fun i => |toReal (y i)| * (|e i| + |e' i|)) (fun i _ => by
      refine le_trans ?_ (mul_le_mulUp _ _)
      rw [toReal_absolute]
      exact mul_le_mul_of_nonneg_left ((add_le_add (aux_abs_le_boxRadius he i)
        (aux_abs_le_boxRadius he' i)).trans (add_le_addUp _ _)) (abs_nonneg _))
  have hgen := aux_sum_le_foldl ((List.finRange Z₁.h).map Z₁.G ++ (List.finRange Z₂.h).map Z₂.G ++
    (List.finRange n).map (fun k i => if i = k then tol else zero))
    (Zonotope.step_generatorReach y) (fun g => |∑ i, toReal (y i) * toReal (g i)|)
    (fun g _ => aux_le_generatorReach y g) zero
  rw [toReal_zero, zero_add] at hgen
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
    ← Fin.sum_univ_def] at hgen
  have hdist := aux_centerDistance_le Z₁ Z₂ y
  have hreach := (hbox _).trans (h.le.trans hdist)
  have hlt := lt_of_le_of_lt (hbox _) (lt_of_lt_of_le h hdist)
  rw [← Fin.sum_univ_def] at hlt
  -- the tolerance's generators: one entry each
  have htol : ∑ k, |∑ i, toReal (y i) * toReal (if i = k then tol else zero)|
      = ∑ k, |toReal (y k)| * |toReal tol| := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [if_neg hi, toReal_zero, mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), if_pos rfl, abs_mul]
  rw [htol] at hgen
  -- the distance of the centers along `y`, through the two points
  have h₁ := aux_dot_combination_le (fun i => toReal (y i)) (fun j i => toReal (Z₁.G j i)) α hα
  have h₂ := aux_dot_combination_le (fun i => toReal (y i)) (fun j i => toReal (Z₂.G j i))
    (fun j => -β j) (fun j => by rw [abs_neg]; exact hβ j)
  have hsum : ∑ i, toReal (y i) * (toReal (Z₂.c i) - toReal (Z₁.c i))
      = (∑ i, toReal (y i) * ∑ j, toReal (Z₁.G j i) * α j)
        + (∑ i, toReal (y i) * ∑ j, toReal (Z₂.G j i) * -β j)
        + ∑ i, toReal (y i) * ((e i - e' i) - ((p + e) i - (p' + e') i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, hpe i, hpe' i, mul_neg, Finset.sum_neg_distrib]
    ring
  -- what is left: the errors and the distance of the points
  have hrest : ∑ i, toReal (y i) * ((e i - e' i) - ((p + e) i - (p' + e') i))
      ≤ (∑ i, |toReal (y i)| * (|e i| + |e' i|)) + ∑ k, |toReal (y k)| * |toReal tol| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have t1 := abs_sub (e i - e' i) ((p + e) i - (p' + e') i)
    have t2 := abs_sub (e i) (e' i)
    linarith [hnear i]
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
