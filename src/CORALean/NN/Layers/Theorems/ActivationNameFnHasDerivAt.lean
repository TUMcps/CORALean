module

public import CORALean.NN.Layers.Definitions.ActivationNameDeriv
public import CORALean.NN.Layers.Definitions.ActivationNameIsSmoothAt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# CORA.cpp's derivatives of the activations are the derivatives

Away from the kinks and steps `ActivationName.deriv` is the derivative of the function of the name.

## Inputs
* `f` – name of the activation
* `t` – point of the real line

## Hypotheses
* `h` – no kink or step at `t`

## Conclusion
* the function has the derivative `f.deriv t` at `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActivationName.fn_hasDerivAt (f : ActivationName) {t : ℝ}
    (h : f.IsSmoothAt t) : -- --- CONCL ---
    HasDerivAt f.fn (f.deriv t) t := by -- --- PROOF ---
  cases f with
  | identity => exact hasDerivAt_id t
  | relu =>
    rcases lt_or_gt_of_ne (h : t ≠ 0) with h | h
    · rw [deriv, if_neg h.not_gt]
      refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      exact max_eq_right hs.le
    · rw [deriv, if_pos h]
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with s hs
      exact max_eq_left hs.le
  | sigmoid =>
    have hp : (1 + Real.exp (-t)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => (1 + Real.exp (-s))⁻¹) _ t :=
      (((hasDerivAt_neg t).exp).const_add 1).inv hp
    refine h1.congr_deriv ?_
    simp only [deriv, Real.sigmoid]
    field_simp
    ring
  -- the quotient of the hyperbolic sine and cosine
  | tanh =>
    have hc := (Real.cosh_pos t).ne'
    have h1 := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
    refine (h1.congr_of_eventuallyEq (.of_forall Real.tanh_eq_sinh_div_cosh)).congr_deriv ?_
    rw [deriv, Real.tanh_eq_sinh_div_cosh]
    field_simp
  | exp => exact Real.hasDerivAt_exp t
  | sin => exact Real.hasDerivAt_sin t
  | cos => exact Real.hasDerivAt_cos t
  -- constant up to `1`, the inverse above
  | reciprocal =>
    rcases lt_or_gt_of_ne (h : t ≠ 1) with h | h
    · rw [deriv, if_neg h.not_gt]
      refine (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      simp [fn, max_eq_right hs.le]
    · rw [deriv, if_pos h, max_eq_left h.le]
      have h0 : t ≠ 0 := (zero_lt_one.trans h).ne'
      refine ((hasDerivAt_inv h0).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds h] with s hs
        simp [fn, max_eq_left hs.le]
      · field_simp
  | square =>
    refine ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv ?_
    simp [deriv]
  | cube =>
    refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul (hasDerivAt_id t)).congr_deriv ?_
    simp [deriv]
    ring
  -- constant on either side of the jump, and between two steps
  | sign =>
    rcases lt_or_gt_of_ne (h : t ≠ 0) with h | h
    · refine (hasDerivAt_const t (-1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      exact Real.sign_of_neg hs
    · refine (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with s hs
      exact Real.sign_of_pos hs
  | floor =>
    have h1 : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun e => h ⌊t⌋ e.symm
    refine (hasDerivAt_const t (⌊t⌋:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds (Int.lt_floor_add_one t)] with s hs hs'
    simp only [fn, Int.floor_eq_iff.mpr ⟨hs.le, hs'⟩]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
