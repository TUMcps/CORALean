module

public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.NN.Layers.Operations.ActivationNameRange
public import CORALean.NN.Layers.Theorems.FloorEnclosureEncloses
public import CORALean.NN.Layers.Theorems.SignEnclosureEncloses

@[expose] public section

/-!
# The range of an activation holds its values

Where `ActivationName.range` gives an interval over `[l, u]`, it holds the function at every point
between them.

## Inputs
* `k` – reduction depth of the elementary functions
* `f` – name of the activation
* `l` – lower end
* `u` – upper end
* `t` – point

## Hypotheses
* `hl` – `t` is at least `l`
* `hu` – `t` is at most `u`

## Conclusion
* the function's value at `t` lies in every range returned
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The bound is one of `expUp k`. -/
private theorem ActivationName.aux_expCap (k : ℕ) : -- --- CONCL ---
    toReal (step_expCap k : 𝕋) ≤ 2 ^ k / 2 := by -- --- PROOF ---
  induction k with
  | zero => simp [step_expCap, toReal_half, toReal_one]
  | succ k ih =>
    rw [step_expCap, Function.iterate_succ_apply', ← step_expCap]
    refine (addDown_le_add _ _).trans ?_
    rw [pow_succ]
    linarith

omit [ToRat 𝕋] in
/-- The square lies in its range. -/
private theorem ActivationName.aux_square {l u : 𝕋} {t : ℝ} (hl : toReal l ≤ t)
    (hu : t ≤ toReal u) : -- --- CONCL ---
    toReal (step_square l u).inf ≤ t * t ∧
      t * t ≤ toReal (step_square l u).sup := by -- --- PROOF ---
  refine ⟨?_, ?_⟩
  · simp only [step_square]
    split_ifs with h1 h2
    · have h := toReal_le_of_le h1
      rw [toReal_zero] at h
      exact (mulDown_le_mul l l).trans (mul_le_mul hl hl h (h.trans hl))
    · have h := toReal_le_of_le h2
      rw [toReal_zero] at h
      have h3 := mulDown_le_mul u u
      nlinarith
    · rw [toReal_zero]
      exact mul_self_nonneg t
  · simp only [step_square, toReal_maximum]
    have h1 := mul_le_mulUp l l
    have h2 := mul_le_mulUp u u
    rcases le_total 0 t with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

omit [ToRat 𝕋] in
/-- The logistic function lies in its range. -/
private theorem ActivationName.aux_sigmoid (k : ℕ) {l u : 𝕋} {t : ℝ} (hl : toReal l ≤ t)
    (hu : t ≤ toReal u) : -- --- CONCL ---
    toReal (step_sigmoid k l u).inf ≤ Real.sigmoid t ∧
      Real.sigmoid t ≤ toReal (step_sigmoid k l u).sup := by -- --- PROOF ---
  have hs : ∀ y : ℝ, 0 < 1 + Real.exp y := fun y => by positivity
  refine ⟨?_, ?_⟩
  · simp only [step_sigmoid]
    split_ifs with h1
    · have h := le_expUp k (neg l) ((toReal_le_of_le h1).trans (aux_expCap k))
      have h2 := add_le_addUp one (expUp k (neg l))
      have h3 : Real.exp (-t) ≤ Real.exp (toReal (neg l)) :=
        Real.exp_le_exp.mpr (by rw [toReal_neg]; linarith)
      have h4 : 1 + Real.exp (-t) ≤ toReal (maximum one (addUp one (expUp k (neg l)))) := by
        rw [toReal_maximum]
        refine le_max_of_le_right ?_
        rw [toReal_one] at h2
        linarith
      have h5 := divDown_le_div one _ ((hs (-t)).trans_le h4)
      rw [toReal_one] at h5
      refine h5.trans ?_
      rw [Real.sigmoid, ← one_div]
      exact one_div_le_one_div_of_le (hs _) h4
    -- no bound of `exp`: zero is below
    · rw [toReal_zero, Real.sigmoid]
      exact (inv_pos.mpr (hs _)).le
  -- above, a denominator of at least one
  · simp only [step_sigmoid]
    rw [Real.sigmoid, ← one_div]
    refine one_div_le_divUp ?_ ?_
    · rw [onePlusExpDown, toReal_maximum, toReal_one]
      exact le_max_left _ _
    · rw [onePlusExpDown, toReal_maximum, toReal_one]
      have h1 := addDown_le_add one (expDown k (neg u))
      have h2 := expDown_le k (neg u)
      have h3 : Real.exp (toReal (neg u)) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by rw [toReal_neg]; linarith)
      rw [toReal_one] at h1
      exact max_le (by linarith [Real.exp_pos (-t)]) (by linarith)

/-- The hyperbolic tangent grows. -/
private theorem ActivationName.aux_tanh {s t : ℝ} (h : s ≤ t) : -- --- CONCL ---
    Real.tanh s ≤ Real.tanh t := by -- --- PROOF ---
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos s) (Real.cosh_pos t)]
  have h1 := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  rw [Real.sinh_sub] at h1
  linarith

/-- The sign grows. -/
private theorem ActivationName.aux_sign {s t : ℝ} (h : s ≤ t) : -- --- CONCL ---
    Real.sign s ≤ Real.sign t := by -- --- PROOF ---
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs]
    rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num
  · rw [Real.sign_zero]
    rcases h.lt_or_eq with h | rfl
    · rw [Real.sign_of_pos h]; norm_num
    · rw [Real.sign_zero]
  · rw [Real.sign_of_pos hs, Real.sign_of_pos (hs.trans_le h)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActivationName.range_mem (k : ℕ) (f : ActivationName) {l u : 𝕋} {t : ℝ}
    (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ J ∈ f.range k l u, toReal J.inf ≤ f.fn t ∧ f.fn t ≤ toReal J.sup := by -- --- PROOF ---
  intro J hJ
  cases f <;> simp only [range, Option.mem_def, Option.some.injEq] at hJ
  case exp =>
    split_ifs at hJ with h
    cases hJ
    exact ⟨(expDown_le k l).trans (Real.exp_le_exp.mpr hl), (Real.exp_le_exp.mpr hu).trans
      (le_expUp k u ((toReal_le_of_le h).trans (aux_expCap k)))⟩
  all_goals subst hJ
  case identity => exact ⟨hl, hu⟩
  case relu =>
    simp only [fn, Real.relu, toReal_maximum, toReal_zero]
    exact ⟨max_le_max hl le_rfl, max_le_max hu le_rfl⟩
  case sigmoid => exact aux_sigmoid k hl hu
  case tanh =>
    refine ⟨(tanhDown_le k l).trans (aux_tanh hl), ?_⟩
    dsimp only
    split_ifs with h
    · exact (aux_tanh hu).trans (tanhUp_ge k u ((toReal_le_of_le h).trans (aux_expCap k)))
    · rw [toReal_one]
      exact (Real.tanh_lt_one t).le
  -- the functions that turn, then those of a monotone denominator
  case sin => exact sinRange_mem k hl hu
  case cos => exact cosRange_mem k hl hu
  case reciprocal =>
    have hp : ∀ a : 𝕋, 0 < toReal (maximum a one) := fun a => by
      rw [toReal_maximum, toReal_one]; exact zero_lt_one.trans_le (le_max_right _ _)
    have h1 := divDown_le_div one _ (hp u)
    have h2 := div_le_divUp one _ (hp l)
    have h0 : (0:ℝ) < max t 1 := zero_lt_one.trans_le (le_max_right _ _)
    rw [toReal_one] at h1 h2
    refine ⟨h1.trans ?_, le_trans ?_ h2⟩
    · refine one_div_le_one_div_of_le h0 ?_
      rw [toReal_maximum, toReal_one]
      exact max_le_max hu le_rfl
    · refine one_div_le_one_div_of_le (hp l) ?_
      rw [toReal_maximum, toReal_one]
      exact max_le_max hl le_rfl
  -- the powers and the steps
  case square => exact aux_square hl hu
  case cube =>
    obtain ⟨h1, h2⟩ := aux_square hl hu
    exact Interval.mul_between_corners h1 h2 hl hu
  case sign =>
    exact ⟨(signEnclosure_encloses.lo_le l).trans (aux_sign hl),
      (aux_sign hu).trans (signEnclosure_encloses.le_hi u)⟩
  case floor =>
    have h1 := (floorEnclosure_encloses (𝕋 := 𝕋)).lo_le l
    have h2 := (floorEnclosure_encloses (𝕋 := 𝕋)).le_hi u
    exact ⟨h1.trans (Int.cast_le.mpr (Int.floor_mono hl)),
      (Int.cast_le.mpr (Int.floor_mono hu)).trans h2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
