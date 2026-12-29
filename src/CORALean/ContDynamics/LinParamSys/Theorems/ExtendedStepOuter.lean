module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsRunFromZero
public import CORALean.ContDynamics.LinParamSys.Operations.Basic
public import CORALean.ContDynamics.LinParamSys.Operations.OverFloat
public import CORALean.ContDynamics.LinParamSys.Operations.EndFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.EndFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.InputFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.OverFloatOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.CartProdExact
public import CORALean.ContSet.Zonotope.Float.Theorems.IsCompact
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter

@[expose] public section

/-!
# A step with a constant input from the extended matrix holds every run

With the state `(x, 1)` the run of `x' = M x + q + w(t)` is one of `[M q; 0 0]` under `(w, 0)`.
The exponential's part is in `overFloat` or `endFloat` of the states `(x, 1)`, the input's in
`inputFloat`.

## Inputs
* `S` – series of the extended matrix
* `normA` – norm bound
* `r` – step
* `R` – start set
* `W` – set of the inputs
* `M` – matrix of the system
* `q` – constant input
* `M'` – extended matrix
* `x` – run
* `w` – input signal

## Hypotheses
* `hM'` – the extended matrix is `[M q; 0 0]`
* `h` – the series encloses the exponential of `r M'`
* `hr` – step positive
* `hnorm` – norm bounded
* `hW0` – origin in the inputs
* `hx0` – run from the start set
* `hwm` – input measurable
* `hwW` – input values in the set
* `hxc` – run continuous
* `hx` – run solves the equation

## Conclusion
* a state is one of the exponential's part plus one of the input's, over the step and at its end
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace MeasureTheory
open scoped Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The extended matrix at an extended state. -/
private theorem aux_mulVec (M : Mat ℝ n n) (q x : Vec ℝ n) (b : ℝ) {M' : Mat ℝ (n + 1) (n + 1)}
    (hM' : M' = Fin.append (fun i => Fin.append (M i) fun _ : Fin 1 => q i)
      (fun _ : Fin 1 => fun _ => 0)) : -- --- CONCL ---
    M' *ᵥ (Fin.append x fun _ : Fin 1 => b)
      = Fin.append (M *ᵥ x + b • q) fun _ : Fin 1 => 0 := by -- --- PROOF ---
  funext i
  show ∑ j, M' i j * (Fin.append x fun _ : Fin 1 => b) j = _
  subst hM'
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.sum_singleton,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (q i)]
    rfl
  · simp only [Fin.append_right, zero_mul, Finset.sum_const_zero]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.StepSeries.Encloses.extendedStep_outer {S : LinParamSys.StepSeries 𝕋 (n + 1)}
    {normA r : 𝕋} {R W : Zonotope (Vec 𝕋 n)} {M : Mat ℝ n n} {q : Vec ℝ n}
    {M' : Mat ℝ (n + 1) (n + 1)}
    (hM' : M' = Fin.append (fun i => Fin.append (M i) fun _ : Fin 1 => q i)
      (fun _ : Fin 1 => fun _ => 0))
    (h : S.Encloses (toReal r • M')) (hr : 0 < toReal r) (hnorm : ‖M'‖ ≤ toReal normA)
    (hW0 : (0 : Vec ℝ n) ∈ W.toSet) {x w : ℝ → Vec ℝ n} (hx0 : x 0 ∈ R.toSet)
    (hwm : AEStronglyMeasurable w (volume.restrict (Set.Icc 0 (toReal r))))
    (hwW : ∀ t ∈ Set.Icc 0 (toReal r), w t ∈ W.toSet)
    (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ t ∈ Set.Icc 0 (toReal r), x t = x 0 + ∫ s in (0:ℝ)..t, (M *ᵥ x s + q + w s))
    : -- --- CONCL ---
    ∀ I ∈ S.inputFloat normA r (LinParamSys.extendFloat W zero),
      let Z := (LinParamSys.extendFloat R one).materialise
      let last := (S.endFloat Z).materialise
      (∀ t ∈ Set.Icc 0 (toReal r),
        ∃ a ∈ ((S.overFloat Z last).project (Fin.castAdd 1 : Fin n → _)).toSet,
        ∃ z ∈ (I.project (Fin.castAdd 1 : Fin n → _)).toSet, x t = a + z) ∧
      ∃ a ∈ (last.project (Fin.castAdd 1 : Fin n → _)).toSet,
        ∃ z ∈ (I.project (Fin.castAdd 1 : Fin n → _)).toSet, x (toReal r) = a + z
      := by -- --- PROOF ---
  intro I hI Z last
  -- 1. the input, `0` outside the step
  classical
  set v : ℝ → Vec ℝ n := (Set.Icc 0 (toReal r)).piecewise w fun _ => 0 with hv
  have hvw : ∀ s ∈ Set.Icc 0 (toReal r), v s = w s := fun s hs => Set.piecewise_eq_of_mem _ _ _ hs
  have hvW : ∀ s, v s ∈ W.toSet := fun s => by
    by_cases hs : s ∈ Set.Icc 0 (toReal r)
    · rw [hvw s hs]; exact hwW s hs
    · rw [hv, Set.piecewise_eq_of_notMem _ _ _ hs]; exact hW0
  have hvi : ∀ a b, IntervalIntegrable v volume a b := by
    intro a b
    obtain ⟨C, hC⟩ := (Zonotope.isCompact_toSet W).isBounded.exists_norm_le
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      (AEStronglyMeasurable.piecewise measurableSet_Icc hwm aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun s => hC _ (hvW s))
  -- 2. the extended run
  let J : Vec ℝ n →L[ℝ] Vec ℝ (n + 1) := LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.append y fun _ : Fin 1 => 0
      map_add' := fun a b => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp only [Pi.add_apply, Fin.append_left, Fin.append_right, add_zero]
      map_smul' := fun a b => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp only [Pi.smul_apply, Fin.append_left, Fin.append_right, RingHom.id_apply,
            smul_zero] }
  have hJ : ∀ y, J y = Fin.append y fun _ : Fin 1 => 0 := fun _ => rfl
  set X : ℝ → Vec ℝ (n + 1) := fun s => Fin.append (x s) fun _ : Fin 1 => 1 with hX
  have hXJ : ∀ s, X s = J (x s) + Fin.append (fun _ : Fin n => 0) fun _ : Fin 1 => 1 := by
    intro s
    rw [hJ]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [hX, Pi.add_apply, Fin.append_left, Fin.append_right, add_zero, zero_add]
  -- it is continuous and solves the extended equation
  have hXc : ContinuousOn X (Set.Icc 0 (toReal r)) := by
    rw [show X = fun s => _ from funext hXJ]
    exact (J.continuous.comp_continuousOn hxc).add continuousOn_const
  have hJvi : ∀ a b, IntervalIntegrable (fun s => J (v s)) volume a b := fun a b =>
    ⟨J.integrable_comp (hvi a b).1, J.integrable_comp (hvi a b).2⟩
  have hXx : ∀ s ∈ Set.Icc 0 (toReal r),
      X s = X 0 + ∫ σ in (0:ℝ)..s, (M' *ᵥ X σ + J (v σ)) := by
    intro s hs
    have hint : IntervalIntegrable (fun σ => M *ᵥ x σ + q + v σ) volume 0 s := by
      refine (IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_)
        intervalIntegrable_const).add (hvi _ _)
      rw [Set.uIcc_of_le hs.1]
      exact ((Matrix.mulVecLin M).continuous_of_finiteDimensional.comp_continuousOn hxc).mono
        (Set.Icc_subset_Icc_right hs.2)
    have h1 : ∫ σ in (0:ℝ)..s, (M' *ᵥ X σ + J (v σ))
        = J (∫ σ in (0:ℝ)..s, (M *ᵥ x σ + q + v σ)) := by
      rw [← J.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      show M' *ᵥ X σ + J (v σ) = J (M *ᵥ x σ + q + v σ)
      rw [map_add J, hX, aux_mulVec M q (x σ) 1 hM', one_smul, hJ (M *ᵥ x σ + q)]
    -- the run itself, with the continued input
    have h2 : x s = x 0 + ∫ σ in (0:ℝ)..s, (M *ᵥ x σ + q + v σ) := by
      refine (hx s hs).trans (congrArg (x 0 + ·) (intervalIntegral.integral_congr fun σ hσ => ?_))
      rw [Set.uIcc_of_le hs.1] at hσ
      show M *ᵥ x σ + q + w σ = M *ᵥ x σ + q + v σ
      rw [hvw σ ⟨hσ.1, hσ.2.trans hs.2⟩]
    rw [h1, hXJ s, hXJ 0, h2, map_add J]
    abel
  -- 3. the split into the exponential and the run from the origin
  have hcart : ∀ (Z : Zonotope (Vec 𝕋 n)) (last : 𝕋) (y : Vec ℝ n), y ∈ Z.toSet →
      (Fin.append y fun _ : Fin 1 => toReal last) ∈ (LinParamSys.extendFloat Z last).toSet := by
    intro Z last y hy
    unfold LinParamSys.extendFloat
    rw [Zonotope.cartProd_exact]
    refine ⟨(y, fun _ => toReal last), ⟨hy, ?_⟩, rfl⟩
    rw [Zonotope.toSet_point]
    rfl
  have hX0 : X 0 ∈ Z.toSet := by
    show _ ∈ (LinParamSys.extendFloat R one).materialise.toSet
    rw [Zonotope.materialise_eq]
    have h := hcart R one _ hx0
    rwa [toReal_one] at h
  have hJV : ∀ y ∈ W.toSet,
      J y ∈ (LinParamSys.extendFloat W zero).toSet := fun y hy => by
    have h := hcart W zero y hy
    rwa [toReal_zero] at h
  -- the start and the origin lie in the extended sets
  have hzero : (0 : Vec ℝ (n + 1))
      ∈ (LinParamSys.extendFloat W zero).toSet := by
    have h := hJV 0 hW0
    rwa [map_zero] at h
  -- superposition, and what the input adds by the time
  have hsplit : ∀ s ∈ Set.Icc 0 (toReal r), ∃ z ∈ I.toSet,
      X s = exp (s • M') *ᵥ X 0 + z := by
    intro s hs
    obtain ⟨z, hzc, hz, hXz⟩ := Real.MatExp.exists_run_from_zero M' hJvi hXc hXx le_rfl hs.1
      (by rw [zero_add]; exact hs.2)
    refine ⟨z s, h.inputFloat_outer hr hnorm hzero hJvi hs (fun σ _ => hJV _ (hvW σ)) hzc
      (fun σ hσ => by simpa only [zero_add] using hz σ hσ) I hI, ?_⟩
    simpa only [zero_add] using hXz s ⟨hs.1, le_rfl⟩
  -- 4. back to the states
  have hproj : ∀ (Y : Zonotope (Vec 𝕋 (n + 1))) (s : ℝ) (a z : Vec ℝ (n + 1)), a ∈ Y.toSet →
      z ∈ I.toSet → X s = a + z → ∃ a ∈ (Y.project (Fin.castAdd 1 : Fin n → _)).toSet,
        ∃ z ∈ (I.project (Fin.castAdd 1 : Fin n → _)).toSet, x s = a + z := by
    intro Y s a z ha hz hXs
    refine ⟨_, Zonotope.project_outer Y _ (Set.mem_image_of_mem _ ha),
      _, Zonotope.project_outer I _ (Set.mem_image_of_mem _ hz), ?_⟩
    funext i
    have h := congrFun hXs (Fin.castAdd 1 i)
    simpa only [hX, Fin.append_left, Pi.add_apply] using h
  -- the end of the exponential's part
  have hlast : exp (toReal r • M') *ᵥ X 0 ∈ last.toSet := by
    show _ ∈ (S.endFloat Z).materialise.toSet
    rw [Zonotope.materialise_eq]
    exact h.endFloat_outer hX0
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨z, hz, hXt⟩ := hsplit t ht
    have h0 : 0 ≤ t / toReal r := div_nonneg ht.1 hr.le
    have h1 : t / toReal r ≤ 1 := (div_le_one hr).mpr ht.2
    have hov := h.overFloat_outer hX0 hlast h0 h1
    rw [sub_self, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hr.ne'] at hov
    exact hproj _ t _ z hov hz hXt
  · obtain ⟨z, hz, hXt⟩ := hsplit (toReal r) ⟨hr.le, le_rfl⟩
    exact hproj _ (toReal r) _ z hlast hz hXt

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
