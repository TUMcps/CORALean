module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeriesEncloses
public import CORALean.ContDynamics.LinParamSys.Operations.InputFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemInputSeriesFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# What an input adds by any time of a step lies in `inputFloat`

`mem_inputSeriesFloat` holds the solution of `x' = M x + v(t)` from `0` at the end of the step. An
earlier time `t` is the end of the run that rests in `0` until `r - t`, whose input is `0` there,
and the input set holds the origin.

## Inputs
* `S` – series
* `normA` – norm bound
* `r` – step
* `V` – input set
* `M` – matrix
* `v` – input signal
* `x` – run
* `t` – time

## Hypotheses
* `h` – the series encloses the exponential of `r M`
* `hr` – step positive
* `hnorm` – norm bounded
* `hV0` – origin in the input set
* `hvi` – input integrable
* `ht` – time within the step
* `hvV` – input values in the set
* `hxc` – run continuous
* `hx` – run solves the equation

## Conclusion
* the state at `t` lies in the computed set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The run delayed by `d` solves the equation with the delayed input. -/
private theorem aux_delay {M : Mat ℝ n n} {v x : ℝ → Vec ℝ n} {t d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ s ∈ Set.Icc 0 t, x s = ∫ σ in (0:ℝ)..s, (Matrix.mulVec M (x σ) + v σ))
    (hvi : ∀ a b, IntervalIntegrable v volume a b) (hxc : ContinuousOn x (Set.Icc 0 t))
    (ht : 0 ≤ t) {g : ℝ → Vec ℝ n} (hg : g = fun σ => Matrix.mulVec M (x (max (σ - d) 0))
      + (Set.Ioi d).indicator (fun σ => v (σ - d)) σ) : -- --- CONCL ---
    ∀ s ∈ Set.Icc 0 (d + t), x (max (s - d) 0) = ∫ σ in (0:ℝ)..s, g σ := by -- --- PROOF ---
  have hx0 : x 0 = 0 := by rw [hx 0 ⟨le_rfl, ht⟩, intervalIntegral.integral_same]
  -- at rest until `d`
  have hrest : ∀ s, 0 ≤ s → s ≤ d → ∫ σ in (0:ℝ)..s, g σ = 0 := by
    intro s hs0 hs
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun σ hσ => ?_).trans (by simp)
    rw [Set.uIcc_of_le hs0] at hσ
    have h1 : max (σ - d) 0 = 0 := max_eq_right (by linarith [hσ.2])
    simp only [hg, h1, hx0, Matrix.mulVec_zero, zero_add]
    exact Set.indicator_of_notMem (fun h => absurd (Set.mem_Ioi.mp h) (by linarith [hσ.2])) _
  intro s hs
  rcases le_total s d with hsd | hsd
  · rw [hrest s hs.1 hsd, max_eq_right (by linarith), hx0]
  -- then the run itself, from `d` on
  have hs' : s - d ∈ Set.Icc 0 t := ⟨by linarith, by linarith [hs.2]⟩
  have hshift : ∫ σ in d..s, g σ
      = ∫ σ in d..s, (fun ρ => Matrix.mulVec M (x ρ) + v ρ) (σ - d) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ => ?_)
    rw [Set.uIoc_of_le hsd] at hσ
    simp only [hg, max_eq_left (show 0 ≤ σ - d by linarith [hσ.1]),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hσ.1)]
  -- all integrands are integrable
  have hint : IntervalIntegrable (fun ρ => Matrix.mulVec M (x ρ) + v ρ) volume 0 (s - d) := by
    refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_) (hvi _ _)
    rw [Set.uIcc_of_le hs'.1]
    exact ((Matrix.mulVecLin M).continuous_of_finiteDimensional.comp_continuousOn hxc).mono
      (Set.Icc_subset_Icc_right hs'.2)
  -- the run from `d` on, and the rest before
  have hshi : IntervalIntegrable (fun σ => (fun ρ => Matrix.mulVec M (x ρ) + v ρ) (σ - d))
      volume d s := by
    have h := hint.comp_sub_right d
    simpa using h
  have hi1 : IntervalIntegrable g volume 0 d := by
    refine (intervalIntegrable_const (c := (0 : Vec ℝ n))).congr ?_
    intro σ hσ
    rw [Set.uIoc_of_le hd] at hσ
    simp only [hg, max_eq_right (show σ - d ≤ 0 by linarith [hσ.2]),
      hx0, Matrix.mulVec_zero, zero_add]
    exact (Set.indicator_of_notMem (fun h => absurd (Set.mem_Ioi.mp h) (by linarith [hσ.2])) _).symm
  have hi2 : IntervalIntegrable g volume d s := by
    refine hshi.congr ?_
    intro σ hσ
    rw [Set.uIoc_of_le hsd] at hσ
    simp only [hg, max_eq_left (show 0 ≤ σ - d by linarith [hσ.1]),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hσ.1)]
  -- the two parts of the integral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hrest d hd le_rfl, zero_add,
    hshift, intervalIntegral.integral_comp_sub_right (fun ρ => Matrix.mulVec M (x ρ) + v ρ) d,
    sub_self, max_eq_left hs'.1]
  exact hx _ hs'


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.StepSeries.Encloses.inputFloat_outer {S : LinParamSys.StepSeries 𝕋 n}
    {normA r : 𝕋} {V : Zonotope (Vec 𝕋 n)} {M : Mat ℝ n n} (h : S.Encloses (toReal r • M))
    (hr : 0 < toReal r) (hnorm : ‖M‖ ≤ toReal normA) (hV0 : (0 : Vec ℝ n) ∈ V.toSet)
    {v x : ℝ → Vec ℝ n} (hvi : ∀ a b, IntervalIntegrable v volume a b) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (toReal r)) (hvV : ∀ s ∈ Set.Icc 0 t, v s ∈ V.toSet)
    (hxc : ContinuousOn x (Set.Icc 0 t))
    (hx : ∀ s ∈ Set.Icc 0 t, x s = ∫ σ in (0:ℝ)..s, (Matrix.mulVec M (x σ) + v σ))
    : -- --- CONCL ---
    ∀ E ∈ S.inputFloat normA r V, x t ∈ E.toSet := by -- --- PROOF ---
  intro E hE
  simp only [LinParamSys.StepSeries.inputFloat, Option.mem_def, Option.map_eq_some_iff] at hE
  obtain ⟨res, hres, rfl⟩ := hE
  rw [Zonotope.materialise_eq]
  set d := toReal r - t with hd
  have hd0 : 0 ≤ d := by linarith [ht.2]
  have hdt : d + t = toReal r := by linarith
  -- the delayed input is in the set, which holds the origin
  set w : ℝ → Vec ℝ n := (Set.Ioi d).indicator fun σ => v (σ - d) with hw
  have hwV : ∀ s ∈ Set.Icc 0 (toReal r), w s ∈ V.toSet := by
    intro s hs
    by_cases hsd : d < s
    · rw [hw, Set.indicator_of_mem (Set.mem_Ioi.mpr hsd)]
      exact hvV _ ⟨by linarith, by linarith [hs.2]⟩
    · rw [hw, Set.indicator_of_notMem (fun h => hsd (Set.mem_Ioi.mp h))]
      exact hV0
  have hwi : ∀ a b, IntervalIntegrable w volume a b := by
    intro a b
    have h := (hvi (a - d) (b - d)).comp_sub_right d
    simp only [sub_add_cancel] at h
    rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator measurableSet_Ioi
  -- the input matrix `1` and the constant input `0`
  have hone : toRealMat (fun i j => if i = j then one else zero : Mat 𝕋 n n) = 1 := by
    funext i j
    rw [Matrix.one_apply]
    show toReal (if i = j then (one : 𝕋) else zero) = _
    split_ifs <;> simp [toReal_one, toReal_zero]
  have hzero : (fun _ => toReal (zero : 𝕋) : Vec ℝ n) = 0 := funext fun _ => toReal_zero
  -- the products of the constant matrix are its powers
  have hP : ∀ (s : List ℝ) (k : ℕ), s.length = k →
      (s.map fun _ => toReal r • M).prod = (toReal r • M) ^ k := fun s k hs => by
    rw [List.map_const', List.prod_replicate, hs]
  obtain ⟨X, hX, hrem⟩ := h.rem_subset
  have hend := (LinParamSys.mem_inputSeriesFloat (A := fun _ => M) (u := w)
    (x := fun s => x (max (s - d) 0)) hr (fun _ _ _ _ => intervalIntegrable_const) (fun _ => hnorm)
    (fun k hk s hs => by rw [hP s _ hs]; exact h.zono_mem k hk)
    (fun k hk s hs => by rw [hP s _ hs]; exact h.int_mem k hk)
    (by have := h.two_le; omega) ⟨X, fun _ => hX, hrem⟩ hwi hV0
    (fun s hs => by rw [hzero, sub_zero]; exact hwV s hs)
    (hxc.comp (Continuous.continuousOn (by fun_prop)) fun s hs =>
      ⟨le_max_right _ _, max_le (by linarith [hs.2]) ht.1⟩)
    (fun s hs => by
      rw [Option.elim_some, hone, hzero]
      simp only [Matrix.one_mulVec, add_zero]
      exact aux_delay hd0 hx hvi hxc ht.1 rfl s (by rw [hdt]; exact hs)) res hres).2
  simp only [show toReal r - d = t by rw [hd]; ring, max_eq_left ht.1] at hend
  exact hend

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
