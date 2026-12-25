module

public import CORALean.NN.Layers.Operations.GuardedNameRange

@[expose] public section

/-!
# The range of a guarded activation holds its values

Each function is monotone on the boxes that pass its guard, and each end is rounded outward.

## Inputs
* `k` – reduction depth of the exponential and of the logarithm
* `p` – steps of the square root and of the logarithm's bisection
* `f` – name of the activation
* `l` – lower end of the box
* `u` – upper end of the box
* `t` – point

## Hypotheses
* `hl` – the point is at least the lower end
* `hu` – the point is at most the upper end

## Conclusion
* the value at the point lies in every range that `GuardedName.range` returns
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `log(1 + e^x) = x + log(1 + e^(-x))`. -/
private theorem GuardedName.aux_reflect (x : ℝ) :
    Real.log (1 + Real.exp x) = x + Real.log (1 + Real.exp (-x)) := by
  have h : 1 + Real.exp x = Real.exp x * (1 + Real.exp (-x)) := by
    rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  rw [h, Real.log_mul (Real.exp_pos x).ne' (by positivity), Real.log_exp]

/-- The lower end of the logarithm of `1 + e^x`. -/
private theorem GuardedName.aux_logDown (k p : ℕ) (x : 𝕋) (hx : toReal x ≤ 0) : -- --- CONCL ---
    toReal (logDown 24 p (onePlusExpDown k x)) ≤
      Real.log (1 + Real.exp (toReal x)) := by -- --- PROOF ---
  -- the argument lies in `[1, 2]`
  have hone : 1 ≤ toReal (onePlusExpDown k x) := by
    rw [onePlusExpDown, toReal_maximum, toReal_one]
    exact le_max_left _ _
  have hle : toReal (onePlusExpDown k x) ≤ 1 + Real.exp (toReal x) := by
    rw [onePlusExpDown, toReal_maximum]
    refine max_le ?_ (le_trans (addDown_le_add one (expDown k x)) ?_)
    · rw [toReal_one]; linarith [Real.exp_pos (toReal x)]
    · rw [toReal_one]; linarith [expDown_le k x]
  have h2 := Real.exp_le_one_iff.mpr hx
  refine (logDown_le 24 p _ hone ?_).trans (Real.log_le_log (by linarith) hle)
  norm_num
  linarith

/-- The upper end of the logarithm of `1 + e^x`. -/
private theorem GuardedName.aux_logUp (k p : ℕ) (x : 𝕋) (hx : toReal x ≤ 0) : -- --- CONCL ---
    Real.log (1 + Real.exp (toReal x)) ≤
      toReal (logUp 24 p (addUp one (expUp k x))) := by -- --- PROOF ---
  have hk : toReal x ≤ 2 ^ k / 2 := hx.trans (by positivity)
  have hup : 1 + Real.exp (toReal x) ≤ toReal (addUp one (expUp k x)) := by
    refine le_trans ?_ (add_le_addUp _ _)
    rw [toReal_one]
    linarith [le_expUp k x hk]
  have hpos : 0 < 1 + Real.exp (toReal x) := by positivity
  exact (Real.log_le_log hpos hup).trans (le_logUp 24 p _ (lt_of_lt_of_le hpos hup))

/-- The lower end of softplus. -/
private theorem GuardedName.aux_softplusLo (k p : ℕ) (x : 𝕋) : -- --- CONCL ---
    toReal (GuardedName.step_softplusLo k p x) ≤
      Real.log (1 + Real.exp (toReal x)) := by -- --- PROOF ---
  unfold GuardedName.step_softplusLo
  split_ifs with h1 h2
  -- above zero, through `-x`
  · have h0 := toReal_le_of_le h1
    rw [toReal_zero] at h0
    have hn : toReal (neg x) ≤ 0 := by rw [toReal_neg]; linarith
    have hb := GuardedName.aux_logDown k p (neg x) hn
    rw [toReal_neg] at hb
    rw [GuardedName.aux_reflect]
    exact (addDown_le_add _ _).trans (by linarith)
  -- below zero, directly
  · have h0 := toReal_le_of_le h2
    rw [toReal_zero] at h0
    exact GuardedName.aux_logDown k p x h0
  -- an undecided sign: zero, which softplus is above
  · rw [toReal_zero]
    exact Real.log_nonneg (by linarith [Real.exp_pos (toReal x)])


/-- The upper end of softplus. -/
private theorem GuardedName.aux_softplusHi (k p : ℕ) (x : 𝕋) : -- --- CONCL ---
    ∀ hi ∈ GuardedName.step_softplusHi k p x,
      Real.log (1 + Real.exp (toReal x)) ≤ toReal hi := by -- --- PROOF ---
  intro hi h
  unfold GuardedName.step_softplusHi at h
  split_ifs at h with h1 h2 <;> cases h
  · have h0 := toReal_le_of_le h1
    rw [toReal_zero] at h0
    have hn : toReal (neg x) ≤ 0 := by rw [toReal_neg]; linarith
    have hb := GuardedName.aux_logUp k p (neg x) hn
    rw [toReal_neg] at hb
    rw [GuardedName.aux_reflect]
    exact le_trans (by linarith) (add_le_addUp _ _)
  · have h0 := toReal_le_of_le h2
    rw [toReal_zero] at h0
    exact GuardedName.aux_logUp k p x h0


-- =======================================  MAIN THEOREM  ======================================= --

theorem GuardedName.range_mem (k p : ℕ) (f : GuardedName) {l u : 𝕋} {t : ℝ}
    (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ J ∈ f.range k p l u, toReal J.inf ≤ f.fn t ∧ f.fn t ≤ toReal J.sup := by -- --- PROOF ---
  intro J hJ
  -- the guard passed, and the range is the two ends
  cases f with
  | inverse =>
    -- `1 / t` falls on the positive numbers
    simp only [range, Option.mem_def] at hJ
    split_ifs at hJ with h
    cases hJ
    rw [Bool.and_eq_true] at h
    have h0 : 0 < toReal l := by simpa [toReal_zero] using toReal_lt_of_ltStrict h.1
    have hu0 : 0 < toReal u := h0.trans_le (hl.trans hu)
    have ht : 0 < t := h0.trans_le hl
    constructor
    · refine (divDown_le_div one u hu0).trans ?_
      rw [toReal_one]
      exact one_div_le_one_div_of_le ht hu
    · refine le_trans ?_ (div_le_divUp one l h0)
      rw [toReal_one]
      exact one_div_le_one_div_of_le h0 hl
  | softplus =>
    -- softplus rises
    simp only [range, Option.mem_def, Option.map_eq_some_iff] at hJ
    obtain ⟨hi, h, rfl⟩ := hJ
    have hlog : ∀ {a b : ℝ}, a ≤ b → Real.log (1 + Real.exp a) ≤ Real.log (1 + Real.exp b) :=
      fun hab => Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr hab])
    exact ⟨(GuardedName.aux_softplusLo k p l).trans (hlog hl),
      (hlog hu).trans (GuardedName.aux_softplusHi k p u hi h)⟩
  | root =>
    -- the root rises
    simp only [range, Option.mem_def] at hJ
    split_ifs at hJ with h
    cases hJ
    exact ⟨(sqrtDown_le p l).trans (Real.sqrt_le_sqrt hl),
      (Real.sqrt_le_sqrt hu).trans (le_sqrtUp p u)⟩
  | invSqrtRoot =>
    -- its inverse falls
    simp only [range, Option.mem_def] at hJ
    split_ifs at hJ with h
    cases hJ
    rw [Bool.and_eq_true] at h
    have h0 : 0 < toReal l := by simpa [toReal_zero] using toReal_lt_of_ltStrict h.1
    have hs : 0 < toReal (sqrtDown p l) := by
      simpa [toReal_zero] using toReal_lt_of_ltStrict h.2
    have ht : 0 < Real.sqrt t := Real.sqrt_pos.mpr (h0.trans_le hl)
    have hsu : Real.sqrt t ≤ toReal (sqrtUp p u) :=
      (Real.sqrt_le_sqrt hu).trans (le_sqrtUp p u)
    simp only [GuardedName.fn, inv_eq_one_div]
    constructor
    · refine (divDown_le_div one _ (ht.trans_le hsu)).trans ?_
      rw [toReal_one]
      exact one_div_le_one_div_of_le ht hsu
    · refine le_trans ?_ (div_le_divUp one _ hs)
      rw [toReal_one]
      exact one_div_le_one_div_of_le hs ((sqrtDown_le p l).trans (Real.sqrt_le_sqrt hl))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
