module

public import CORALean.ContSet.Interval.Float.Theorems.MulBetweenCorners
public import CORALean.NN.Layers.Definitions.ActivationNameDeriv
public import CORALean.NN.Layers.Operations.ActivationNameDerivRange
public import CORALean.NN.Layers.Theorems.ActivationNameRangeMem

@[expose] public section

/-!
# The range of the derivative holds its values

Where `ActivationName.derivRange` gives an interval over `[l, u]`, it holds the derivative at every
point between them, at a kink the `0` that CORA.cpp takes.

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
* the derivative at `t` lies in every range returned
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ActivationName.derivRange_mem (k : ℕ) (f : ActivationName) {l u : 𝕋} {t : ℝ}
    (hl : toReal l ≤ t) (hu : t ≤ toReal u) : -- --- CONCL ---
    ∀ J ∈ f.derivRange k l u, toReal J.inf ≤ f.deriv t ∧ f.deriv t
      ≤ toReal J.sup := by -- --- PROOF ---
  intro J hJ
  cases f <;> simp only [derivRange, Option.mem_def, Option.some.injEq, Option.map_eq_some_iff,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hJ
  case exp => exact range_mem k .exp hl hu J hJ
  case sin => exact range_mem k .cos hl hu J hJ
  case sigmoid =>
    obtain ⟨V, hV, rfl⟩ := hJ
    obtain ⟨h1, h2⟩ := range_mem k .sigmoid hl hu V hV
    have h3 := subDown_le_sub one V.sup
    have h4 := sub_le_subUp one V.inf
    rw [toReal_one] at h3 h4
    simp only [fn] at h1 h2
    exact Interval.mul_between_corners h1 h2 (by linarith) (by linarith)
  -- one less the square of the function's value
  case tanh =>
    obtain ⟨V, hV, s, hs, rfl⟩ := hJ
    obtain ⟨h1, h2⟩ := range_mem k .tanh hl hu V hV
    obtain ⟨h5, h6⟩ := range_mem k .square h1 h2 s hs
    have h3 := subDown_le_sub one s.sup
    have h4 := sub_le_subUp one s.inf
    rw [toReal_one] at h3 h4
    simp only [fn] at h5 h6
    exact ⟨h3.trans (by simp only [deriv]; linarith), le_trans (by simp only [deriv]; linarith) h4⟩
  case cos =>
    obtain ⟨V, hV, rfl⟩ := hJ
    obtain ⟨h1, h2⟩ := range_mem k .sin hl hu V hV
    simp only [toReal_neg, deriv]
    exact ⟨neg_le_neg h2, neg_le_neg h1⟩
  -- zero up to `1`, less the square above
  case reciprocal =>
    obtain ⟨V, hV, s, hs, rfl⟩ := hJ
    obtain ⟨h1, h2⟩ := range_mem k .reciprocal hl hu V hV
    obtain ⟨h5, h6⟩ := range_mem k .square h1 h2 s hs
    simp only [fn] at h5 h6
    have h0 := mul_self_nonneg (1 / max t 1)
    simp only [deriv]
    constructor
    · split_ifs with ha hb hb
      · have := toReal_le_of_le ha
        rw [toReal_one] at this
        linarith
      · rw [toReal_zero]
      · rw [toReal_neg]; linarith
      · rw [toReal_neg]; linarith
    -- the upper end
    · split_ifs with ha hb hb
      · rw [toReal_neg]; linarith
      · rw [toReal_zero]; linarith
      · have := toReal_lt_of_ltStrict hb
        rw [toReal_one] at this
        linarith
      · rw [toReal_zero]
  case cube =>
    obtain ⟨s, hs, rfl⟩ := hJ
    obtain ⟨h1, h2⟩ := range_mem k .square hl hu s hs
    have h3 := addDown_le_add one (addDown one one : 𝕋)
    have h4 := addDown_le_add (one : 𝕋) one
    have h5 := add_le_addUp one (addUp one one : 𝕋)
    have h6 := add_le_addUp (one : 𝕋) one
    rw [toReal_one] at h3 h4 h5 h6
    exact Interval.mul_between_corners h1 h2 (by linarith) (by linarith)
  -- the names whose range takes no function
  all_goals subst hJ
  case identity => simp [deriv, toReal_one]
  case sign => simp [deriv, toReal_zero]
  case floor => simp [deriv, toReal_zero]
  case relu =>
    simp only [deriv]
    constructor
    · split_ifs with ha hb hb
      · rw [toReal_one]
      · have := toReal_lt_of_ltStrict ha
        rw [toReal_zero] at this
        linarith
      · rw [toReal_zero]; exact zero_le_one
      · rw [toReal_zero]
    -- the upper end
    · split_ifs with ha hb hb
      · have := toReal_le_of_le hb
        rw [toReal_zero] at this
        linarith
      · rw [toReal_one]
      · rw [toReal_zero]
      · rw [toReal_one]; exact zero_le_one
  case square =>
    have h1 := addDown_le_add l l
    have h2 := add_le_addUp u u
    simp only [deriv]
    exact ⟨by linarith, by linarith⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
