module

public import CORALean.ContSet.Taylm.Float.Theorems.TaylorCoefRangeTrigMem
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import CORALean.NN.Layers.Operations.ActivationNameImage
public import CORALean.NN.Layers.Theorems.ActivationNameRangeMem

@[expose] public section

/-!
# The image of an interval holds the activation

Where `ActivationName.image` gives an interval for `[l, u]`, it holds the function at every point
of `[l, u]`.

## Inputs
* `k` – reduction depth of the elementary functions
* `p` – tuning of the sine and cosine
* `f` – name of the activation
* `l` – lower end
* `u` – upper end
* `t` – point

## Hypotheses
* `hl` – `t` is at least `l`
* `hu` – `t` is at most `u`

## Conclusion
* the function's value at `t` lies in every image returned
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every activation but `square`, `sin`, `cos` and `reciprocal` increases. -/
private theorem ActivationName.aux_monotone {f : ActivationName} (h1 : f ≠ .sin) (h2 : f ≠ .cos)
    (h3 : f ≠ .square) (h4 : f ≠ .reciprocal) : -- --- CONCL ---
    Monotone f.fn := by -- --- PROOF ---
  intro a b hab
  -- one case per name, the four others are excluded
  cases f with
  | identity => exact hab
  | relu => exact max_le_max hab le_rfl
  | sigmoid => exact Real.sigmoid_strictMono.monotone hab
  | tanh =>
    -- `sinh a cosh b ≤ sinh b cosh a`, as `sinh (b - a) ≥ 0`
    change Real.tanh a ≤ Real.tanh b
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
    have h := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hab)
    rw [Real.sinh_sub] at h
    linarith
  | exp => exact Real.exp_le_exp.mpr hab
  | cube =>
    change a * a * a ≤ b * b * b
    simpa [pow_three, mul_assoc] using (show Odd 3 by decide).strictMono_pow.monotone hab
  | sign =>
    -- by the signs of both arguments
    change Real.sign a ≤ Real.sign b
    rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, ha, hb] <;> linarith
  | floor => exact Int.cast_le.mpr (Int.floor_le_floor hab)
  | sin => exact absurd rfl h1
  | cos => exact absurd rfl h2
  | square => exact absurd rfl h3
  | reciprocal => exact absurd rfl h4


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActivationName.image_mem (k p : ℕ) (f : ActivationName) {l u : 𝕋} {t : ℝ}
    (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ I ∈ ActivationName.image k p f l u,
      toReal I.inf ≤ f.fn t ∧ f.fn t ≤ toReal I.sup := by -- --- PROOF ---
  intro I h
  rw [Option.mem_def] at h
  -- an increasing function lies between the ranges of the two ends
  have mono : f ≠ .sin → f ≠ .cos → f ≠ .square → f ≠ .reciprocal →
      (f.range k l l).bind (fun a => (f.range k u u).bind fun b =>
        some (⟨a.inf, b.sup⟩ : Interval 𝕋)) = some I →
      toReal I.inf ≤ f.fn t ∧ f.fn t ≤ toReal I.sup := by
    intro h1 h2 h3 h4 hI
    obtain ⟨a, ha, hI⟩ := Option.bind_eq_some_iff.mp hI
    obtain ⟨b, hb, hI⟩ := Option.bind_eq_some_iff.mp hI
    cases hI
    have hm := ActivationName.aux_monotone h1 h2 h3 h4
    exact ⟨(ActivationName.range_mem k f le_rfl le_rfl _ ha).1.trans (hm hl),
      (hm hu).trans (ActivationName.range_mem k f le_rfl le_rfl _ hb).2⟩
  cases f with
  -- sine and cosine hold by their peaks, the square by its range
  | sin =>
    cases h
    exact Taylm.rangeTrig_mem p false ⟨hl, hu⟩
  | cos =>
    cases h
    exact Taylm.rangeTrig_mem p true ⟨hl, hu⟩
  | square => exact ActivationName.range_mem k _ hl hu _ h
  | reciprocal =>
    -- it falls: the lower end from `u`, the upper from `l`
    change (ActivationName.reciprocal.range k u u).bind (fun a =>
      (ActivationName.reciprocal.range k l l).bind fun b =>
        some (⟨a.inf, b.sup⟩ : Interval 𝕋)) = some I at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have anti : Antitone ActivationName.reciprocal.fn := fun x y hxy =>
      one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (le_max_right _ _))
        (max_le_max hxy le_rfl)
    exact ⟨(ActivationName.range_mem k _ le_rfl le_rfl _ ha).1.trans (anti hu),
      (anti hl).trans (ActivationName.range_mem k _ le_rfl le_rfl _ hb).2⟩
  -- the increasing ones
  | identity => exact mono nofun nofun nofun nofun h
  | relu => exact mono nofun nofun nofun nofun h
  | sigmoid => exact mono nofun nofun nofun nofun h
  | tanh => exact mono nofun nofun nofun nofun h
  | exp => exact mono nofun nofun nofun nofun h
  | cube => exact mono nofun nofun nofun nofun h
  | sign => exact mono nofun nofun nofun nofun h
  | floor => exact mono nofun nofun nofun nofun h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
