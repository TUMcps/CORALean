module

public import CORALean.ContSet.PolyZonotope.Float.Operations.NewtonTestTerms
public import CORALean.Global.ExistsUniqueZeroOfNewtonTest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A passed Newton test of polynomials proves a common zero

Between two points of the ball every polynomial has a slope, its gradient at a point between them
(mean value theorem), and the gradient is off from that at the candidate by at most the bound of the
test. `existsUnique_zero_of_newtonTest` does the rest.

## Inputs
* `F` – the polynomials, by their terms
* `a` – candidate
* `ind` – the variables that are free
* `C` – approximate inverse
* `r` – radius

## Hypotheses
* `h` – the test passes

## Conclusion
* a point of the box `[-1, 1]ᴺ` is a zero of every polynomial
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {N K : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private noncomputable def aux_value (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℝ) : ℝ :=
  (F.map fun t => (t.2 : ℝ) * ∏ j, v j ^ t.1 j).sum

private noncomputable def aux_slope (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℝ) (l : Fin N) : ℝ :=
  (F.map fun t => (t.2 : ℝ) * t.1 l * ∏ j, v j ^ newtonTestTerms.step_down t.1 l j).sum

private theorem aux_value_cast (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℚ) :
    ((newtonTestTerms.step_value F v : ℚ) : ℝ) = aux_value F fun j => v j := by
  simp [newtonTestTerms.step_value, aux_value, newtonTestTerms.step_monomial,
    Rat.cast_list_sum, Function.comp_def]

private theorem aux_slope_cast (F : List ((Fin N → ℕ) × ℚ)) (v : Fin N → ℚ) (l : Fin N) :
    ((newtonTestTerms.step_slope F v l : ℚ) : ℝ) = aux_slope F (fun j => v j) l := by
  simp [newtonTestTerms.step_slope, aux_slope, newtonTestTerms.step_monomial,
    Rat.cast_list_sum, Function.comp_def]

/-- Numbers near each other stay so in a product: `x` from `y`, `y` of size at most `B`. -/
private theorem aux_near_mul {x y A B x' y' A' B' : ℝ} (h : |x - y| ≤ A - B ∧ |y| ≤ B)
    (h' : |x' - y'| ≤ A' - B' ∧ |y'| ≤ B') : -- --- CONCL ---
    |x * x' - y * y'| ≤ A * A' - B * B' ∧ |y * y'| ≤ B * B' := by -- --- PROOF ---
  have hx' : |x'| ≤ A' := by
    have := abs_add_le (x' - y') y'
    rw [sub_add_cancel] at this
    linarith [h'.1, h'.2]
  have hB : 0 ≤ B := (abs_nonneg _).trans h.2
  refine ⟨?_, by rw [abs_mul]; exact mul_le_mul h.2 h'.2 (abs_nonneg _) hB⟩
  -- the difference in two steps
  have h1 : |(x - y) * x'| ≤ (A - B) * A' := by
    rw [abs_mul]
    exact mul_le_mul h.1 hx' (abs_nonneg _) ((abs_nonneg _).trans h.1)
  have h2 : |y * (x' - y')| ≤ B * (A' - B') := by
    rw [abs_mul]
    exact mul_le_mul h.2 h'.1 (abs_nonneg _) hB
  calc |x * x' - y * y'| = |(x - y) * x' + y * (x' - y')| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ A * A' - B * B' := by linarith

private theorem aux_near_pow {x y s : ℝ} (h : |x - y| ≤ s) (e : ℕ) : -- --- CONCL ---
    |x ^ e - y ^ e| ≤ (|y| + s) ^ e - |y| ^ e ∧ |y ^ e| ≤ |y| ^ e := by -- --- PROOF ---
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [pow_succ]
    exact aux_near_mul ih ⟨by linarith, le_rfl⟩

/-- A monomial near the point `y` is off by at most the difference of the sizes. -/
private theorem aux_near_prod {x y s : Fin N → ℝ} (h : ∀ j, |x j - y j| ≤ s j)
    (e : Fin N → ℕ) : -- --- CONCL ---
    |∏ j, x j ^ e j - ∏ j, y j ^ e j| ≤
      ∏ j, (|y j| + s j) ^ e j - ∏ j, |y j| ^ e j := by -- --- PROOF ---
  have key : ∀ S : Finset (Fin N),
      |∏ j ∈ S, x j ^ e j - ∏ j ∈ S, y j ^ e j| ≤
        ∏ j ∈ S, (|y j| + s j) ^ e j - ∏ j ∈ S, |y j| ^ e j ∧
      |∏ j ∈ S, y j ^ e j| ≤ ∏ j ∈ S, |y j| ^ e j := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simp only [Finset.prod_insert hj]
      exact aux_near_mul (aux_near_pow (h j) (e j)) ih
  exact (key Finset.univ).1

/-- The derivative near the point `y` is off by at most the bound of the test. -/
private theorem aux_spread (F : List ((Fin N → ℕ) × ℚ)) {x : Fin N → ℝ} {a s : Fin N → ℚ}
    (h : ∀ j, |x j - a j| ≤ s j) (l : Fin N) : -- --- CONCL ---
    |aux_slope F x l - aux_slope F (fun j => a j) l| ≤
      (newtonTestTerms.step_spread F a s l : ℚ) := by -- --- PROOF ---
  induction F with
  | nil => simp [aux_slope, newtonTestTerms.step_spread]
  | cons t F ih =>
    have hs : (newtonTestTerms.step_spread (t :: F) a s l : ℚ) = |t.2| * t.1 l *
        (newtonTestTerms.step_monomial (fun j => |a j| + s j) (newtonTestTerms.step_down t.1 l) -
          newtonTestTerms.step_monomial (fun j => |a j|) (newtonTestTerms.step_down t.1 l)) +
        newtonTestTerms.step_spread F a s l := by simp [newtonTestTerms.step_spread]
    have hv : ∀ v : Fin N → ℝ, aux_slope (t :: F) v l =
        (t.2 : ℝ) * t.1 l * ∏ j, v j ^ newtonTestTerms.step_down t.1 l j + aux_slope F v l :=
      fun v => by simp [aux_slope]
    -- the first term, and the rest by induction
    have h1 := mul_le_mul_of_nonneg_left (aux_near_prod h (newtonTestTerms.step_down t.1 l))
      (show 0 ≤ |(t.2 : ℝ)| * t.1 l by positivity)
    rw [hv, hv, hs, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    push_cast [newtonTestTerms.step_monomial]
    refine add_le_add (le_trans (le_of_eq ?_) h1) ih
    rw [abs_mul, abs_mul, Nat.abs_cast]

/-- The derivative of a polynomial along a line. -/
private theorem aux_deriv (F : List ((Fin N → ℕ) × ℚ)) (u d : Fin N → ℝ) (t : ℝ) : -- --- CONCL ---
    HasDerivAt (fun t => aux_value F fun j => u j + t * d j)
      (∑ l, d l * aux_slope F (fun j => u j + t * d j) l) t := by -- --- PROOF ---
  induction F with
  | nil => simpa [aux_value, aux_slope] using hasDerivAt_const t (0 : ℝ)
  | cons m F ih =>
    have hline : ∀ j : Fin N, HasDerivAt (fun t : ℝ => (u j + t * d j) ^ m.1 j)
        (m.1 j * (u j + t * d j) ^ (m.1 j - 1) * d j) t := fun j => by
      have := ((hasDerivAt_id t).mul_const (d j)).const_add (u j)
      simpa using this.fun_pow (m.1 j)
    -- the product rule
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => hline j
    have h := (hprod.const_mul (m.2 : ℝ)).add ih
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hm : ∏ j, (u j + t * d j) ^ newtonTestTerms.step_down m.1 l j =
          (∏ j ∈ Finset.univ.erase l, (u j + t * d j) ^ m.1 j) *
            (u l + t * d l) ^ (m.1 l - 1) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
        refine congrArg₂ _ (Finset.prod_congr rfl fun j hj => ?_) ?_
        · simp [newtonTestTerms.step_down, Finset.ne_of_mem_erase hj]
        · simp [newtonTestTerms.step_down]
      simp only [aux_slope, List.map_cons, List.sum_cons, hm, smul_eq_mul]
      ring
    · simp [aux_value]

/-- The variables with the free ones at `z`. -/
private noncomputable def aux_place (a : Fin N → ℚ) (ind : Fin K → Fin N) (z : Fin K → ℝ) :
    Fin N → ℝ := fun l => a l + ∑ j, if ind j = l then z j - a (ind j) else 0

/-- They are within the radii of the candidate. -/
private theorem aux_place_near {a : Fin N → ℚ} {ind : Fin K → Fin N} {r : ℚ}
    (hind : ∀ i j, ind i = ind j → i = j) {z : Fin K → ℝ}
    (hz : z ∈ Metric.closedBall (fun j => (a (ind j) : ℝ)) (r : ℝ)) (l : Fin N) : -- --- CONCL ---
    |aux_place a ind z l - a l| ≤ (newtonTestTerms.step_radius ind r l : ℚ) := by -- --- PROOF ---
  rw [aux_place, add_sub_cancel_left, newtonTestTerms.step_radius]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j (fun i _ hi => if_neg fun e => hi (hind _ _ e)) (by simp),
      if_pos rfl]
    have := (dist_le_pi_dist z (fun j => (a (ind j) : ℝ)) j).trans hz
    rwa [Real.dist_eq] at this
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun e => h ⟨j, e⟩]
    simp

/-- The slope of a polynomial between two points of the ball: its gradient in between. -/
private theorem aux_between (F : List ((Fin N → ℕ) × ℚ)) {a : Fin N → ℚ} {ind : Fin K → Fin N}
    {r : ℚ} {z z' : Fin K → ℝ} (hz : z ∈ Metric.closedBall (fun j => (a (ind j) : ℝ)) (r : ℝ))
    (hz' : z' ∈ Metric.closedBall (fun j => (a (ind j) : ℝ)) (r : ℝ)) : -- --- CONCL ---
    ∃ y ∈ Metric.closedBall (fun j => (a (ind j) : ℝ)) (r : ℝ),
      aux_value F (aux_place a ind z) - aux_value F (aux_place a ind z') =
        ∑ j, aux_slope F (aux_place a ind y) (ind j) * (z j - z' j) := by -- --- PROOF ---
  set d : Fin N → ℝ := fun l => ∑ j, if ind j = l then z j - z' j else 0 with hd
  have hline : ∀ t : ℝ, (fun l => aux_place a ind z' l + t * d l) =
      aux_place a ind (fun j => z' j + t * (z j - z' j)) := fun t => by
    funext l
    simp only [aux_place, hd, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> ring
  -- the mean value theorem on the segment
  have hder := aux_deriv F (aux_place a ind z') d
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t _ => hder t
  refine ⟨fun j => z' j + t * (z j - z' j), ?_, ?_⟩
  · have := (convex_closedBall (fun j => (a (ind j) : ℝ)) (r : ℝ)) hz' hz
      (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have he : (1 - t) • z' + t • z = fun j => z' j + t * (z j - z' j) := funext fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [he] at this
  · rw [hline, hline, hline] at he
    simp only [one_mul, zero_mul, add_zero, sub_zero, div_one, add_sub_cancel] at he
    rw [← he]
    simp only [hd, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_mul, mul_comm]


-- =======================================  MAIN THEOREM  ======================================= --

theorem newtonTestTerms_zero {F : Fin K → List ((Fin N → ℕ) × ℚ)} {a : Fin N → ℚ}
    {ind : Fin K → Fin N} {C : Fin K → Fin K → ℚ} {r : ℚ}
    (h : newtonTestTerms F a ind C r = true) : -- --- CONCL ---
    ∃ v : Fin N → ℝ, (∀ l, |v l| ≤ 1) ∧
      ∀ i, ((F i).map fun t => (t.2 : ℝ) * ∏ j, v j ^ t.1 j).sum = 0 := by -- --- PROOF ---
  rw [newtonTestTerms, decide_eq_true_eq] at h
  obtain ⟨hr, hind, hbox, hq⟩ := h
  set c : Fin K → ℝ := fun j => a (ind j) with hc
  have hplace : aux_place a ind c = fun l => (a l : ℝ) := by
    funext l
    simp [aux_place, hc]
  -- the residual of a slope matrix whose rows are gradients in the ball
  have hres : ∀ y : Fin K → Fin K → ℝ, (∀ k, y k ∈ Metric.closedBall c (r : ℝ)) → ∀ i,
      ∑ j, |(1 - (Matrix.of fun i k => (C i k : ℝ)) *
        Matrix.of fun k j => aux_slope (F k) (aux_place a ind (y k)) (ind j)) i j| ≤
        ((newtonTestTerms.step_residual F a ind C r i : ℚ) : ℝ) := fun y hy i => by
    rw [newtonTestTerms.step_residual, Rat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hoff : |∑ k, (C i k : ℝ) * (aux_slope (F k) (aux_place a ind (y k)) (ind j) -
        aux_slope (F k) (fun l => a l) (ind j))| ≤ ∑ k, |(C i k : ℝ)| *
          ((newtonTestTerms.step_spread (F k) a (newtonTestTerms.step_radius ind r) (ind j) : ℚ)
            : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (aux_spread (F k) (aux_place_near hind (hy k)) (ind j)) (abs_nonneg _)
    -- the entry at the candidate, and what is off
    have hsplit : (1 - (Matrix.of fun i k => (C i k : ℝ)) *
        Matrix.of fun k j => aux_slope (F k) (aux_place a ind (y k)) (ind j)) i j =
        ((if i = j then 1 else 0) - ∑ k, (C i k : ℝ) * aux_slope (F k) (fun l => a l) (ind j)) -
          ∑ k, (C i k : ℝ) * (aux_slope (F k) (aux_place a ind (y k)) (ind j) -
            aux_slope (F k) (fun l => a l) (ind j)) := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, mul_sub,
        Finset.sum_sub_distrib]
      ring
    -- the two parts of the bound
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    push_cast [aux_slope_cast, apply_ite]
    exact add_le_add le_rfl hoff
  -- the test, read over the reals
  obtain ⟨z, ⟨hz, h0⟩, -⟩ := existsUnique_zero_of_newtonTest
    (fun z i => aux_value (F i) (aux_place a ind z)) c (r := (r : ℝ)) (by exact_mod_cast hr)
    (Matrix.of fun i k => (C i k : ℝ))
    (fun i => ((newtonTestTerms.step_residual F a ind C r i : ℚ) : ℝ)) (fun z hz z' hz' => by
      choose y hy he using fun k => aux_between (F k) hz hz'
      exact ⟨_, funext fun k => he k, hres y hy⟩)
    (fun i => ((Rat.cast_lt (K := ℝ)).mpr (hq i).1).trans_eq Rat.cast_one) fun i => by
      have := (Rat.cast_le (K := ℝ)).mpr (hq i).2
      push_cast [aux_value_cast] at this
      simpa only [hplace, Matrix.mulVec, dotProduct, Matrix.of_apply] using this
  -- the zero lies in the unit box
  refine ⟨aux_place a ind z, fun l => ?_, fun i => congrFun h0 i⟩
  have h1 := aux_place_near hind hz l
  have h2 : |(a l : ℝ)| + (newtonTestTerms.step_radius ind r l : ℚ) ≤ 1 := by
    exact_mod_cast hbox l
  have h3 := abs_add_le (aux_place a ind z l - a l) (a l : ℝ)
  rw [sub_add_cancel] at h3
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
