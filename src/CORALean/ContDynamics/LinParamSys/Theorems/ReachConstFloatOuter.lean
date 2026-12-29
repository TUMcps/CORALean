module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExistsRunFromZero
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachConstFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.EndFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.MemInputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.OverFloatOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.StepSeriesFloatEncloses
public import CORALean.ContDynamics.Reach.Theorems.StepsSpecToReal
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax

@[expose] public section

/-!
# The steps at a constant matrix hold every run

A state of the run is `e^{θ r M}` of the start of its step plus the run from the origin under the
same input. The first is in `endFloat` or `overFloat`, the second in what `mem_inputSeriesFloat`
gives, whose chord of the constant input joins the ends of the segments.

## Inputs
* `A` – matrix zonotope of the system
* `B` – input matrix, if any
* `c` – constant offset
* `uTrans` – center of the inputs
* `params` – start set, inputs around their center, horizon
* `k` – intermediate order
* `options` – step, Taylor order, zonotope order

## Hypotheses
* `hU0` – the origin is in the inputs around their center

## Conclusion
* the sets of the steps hold every run at one member of `A`, the point sets at the ends of the
  steps and the interval sets at every time
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic NormedSpace ContSet ContSetLike
open MeasureTheory
open scoped Pointwise Matrix

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A sum of members of two zonotopes. -/
private theorem aux_add {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {a b : Vec ℝ n} (ha : a ∈ Z₁.toSet)
    (hb : b ∈ Z₂.toSet) : a + b ∈ (Plus.plus Z₁ Z₂).toSet :=
  Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add ha hb)

omit [ToRat 𝕋] in
/-- A reduced zonotope holds what the zonotope holds. -/
private theorem aux_reduce {Z : Zonotope (Vec 𝕋 n)} (ρ : ℕ) {a : Vec ℝ n} (ha : a ∈ Z.toSet) :
    a ∈ (Reduce.reduce Z ρ).toSet :=
  Reduce.reduce_outer Z ρ ha

omit [ToRat 𝕋] in
/-- The input, continued by its center outside the horizon, is integrable. -/
private theorem aux_input {U : Zonotope (Vec 𝕋 m)} (hU0 : (0 : Vec ℝ m) ∈ U.toSet) {p : Vec ℝ m}
    {H : ℝ} {u : ℝ → Vec ℝ m} (hm : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 H)))
    (hu : ∀ s ∈ Set.Icc 0 H, u s - p ∈ U.toSet) : -- --- CONCL ---
    ∃ w : ℝ → Vec ℝ m, (∀ s ∈ Set.Icc 0 H, w s = u s) ∧ (∀ s, w s - p ∈ U.toSet) ∧
      ∀ a b, IntervalIntegrable w volume a b := by -- --- PROOF ---
  classical
  set w : ℝ → Vec ℝ m := (Set.Icc 0 H).piecewise u fun _ => p with hw
  have hwr : ∀ s ∈ Set.Icc 0 H, w s = u s := fun s hs => Set.piecewise_eq_of_mem _ _ _ hs
  have hwU : ∀ s, w s - p ∈ U.toSet := fun s => by
    by_cases hs : s ∈ Set.Icc 0 H
    · rw [hwr s hs]; exact hu s hs
    · rw [hw, Set.piecewise_eq_of_notMem _ _ _ hs, sub_self]; exact hU0
  refine ⟨w, hwr, hwU, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := (Zonotope.isCompact_toSet U).isBounded.exists_norm_le
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C + ‖p‖) measure_Ioc_lt_top.ne ?_
    (Filter.Eventually.of_forall fun s => ?_)
  · exact AEStronglyMeasurable.piecewise measurableSet_Icc hm aestronglyMeasurable_const
  · calc ‖w s‖ = ‖(w s - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ C + ‖p‖ := (norm_add_le _ _).trans (by gcongr; exact hC _ (hwU s))


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.reachConstFloat_outer (A : Zonotope (Mat 𝕋 n n)) (B : Option (Mat 𝕋 n m))
    (c : Vec 𝕋 n) (uTrans : Vec 𝕋 m)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ) (k : ℕ)
    (options : LinearSys.ReachFloatOptions 𝕋) (hU0 : (0 : Vec ℝ m) ∈ params.U.toSet)
    : -- --- CONCL ---
    ∀ Rs ∈ LinParamSys.reachConstFloat A B c uTrans params k options,
      ∃ N : ℕ, (N : ℝ) * toReal options.Δt = (params.tFinal : ℝ) - params.tStart ∧
        Rs.length = N ∧ ∀ {M : Mat ℝ n n} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {H : ℝ},
          H = (params.tFinal : ℝ) - params.tStart → M ∈ A.toSet → x 0 ∈ params.X₀.toSet →
          AEStronglyMeasurable u (volume.restrict (Set.Icc 0 H)) →
          (∀ t ∈ Set.Icc 0 H, u t - (fun j => toReal (uTrans j)) ∈ params.U.toSet) →
          ContinuousOn x (Set.Icc 0 H) →
          (∀ t ∈ Set.Icc 0 H, x t = x 0 + ∫ s in (0:ℝ)..t,
            (M *ᵥ x s + (B.elim 0 toRealMat *ᵥ u s + fun i => toReal (c i)))) →
          ∀ (j : ℕ) (hj : j < Rs.length), x (((j : ℝ) + 1) * toReal options.Δt) ∈ Rs[j].Rtp.toSet ∧
            ∀ t ∈ Set.Icc ((j : ℝ) * toReal options.Δt) (((j : ℝ) + 1) * toReal options.Δt),
              x t ∈ Rs[j].Rti.toSet := by -- --- PROOF ---
  intro Rs hRs
  obtain ⟨X₀, U, tStart, tFinal⟩ := params
  obtain ⟨⟨Δt, η⟩, ρ⟩ := options
  dsimp only at hRs hU0 ⊢
  simp only [LinParamSys.reachConstFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hRs
  obtain ⟨N, hN, S, hS, I, hI, rfl⟩ := hRs
  obtain ⟨-, hNr⟩ := Reach.steps_spec_toReal _ hN
  obtain ⟨hr, hEnc⟩ := LinParamSys.stepSeriesFloat_encloses A Δt k η S hS
  set r := toReal Δt with hrdef
  refine ⟨N, hNr, List.length_iterate .., ?_⟩
  intro M x u H hH hM hx0 hum huU hxc hx j hj
  rw [List.length_iterate] at hj
  rw [← hH] at hNr
  have hS' := hEnc M hM
  -- 1. the input signal in state coordinates
  obtain ⟨w, hwu, hwU, hwi⟩ := aux_input hU0 hum huU
  set v : ℝ → Vec ℝ n := fun s => B.elim 0 toRealMat *ᵥ w s + fun i => toReal (c i) with hv
  have hvi : ∀ a b, IntervalIntegrable v volume a b := fun a b =>
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (B.elim 0 toRealMat))).integrable_comp
      (hwi a b).1 |> fun h => ⟨h, (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (B.elim 0 toRealMat))).integrable_comp (hwi a b).2⟩ :
      IntervalIntegrable (fun s => B.elim 0 toRealMat *ᵥ w s) volume a b).add
      intervalIntegrable_const
  have hxv : ∀ s ∈ Set.Icc 0 H, x s = x 0 + ∫ σ in (0:ℝ)..s, (M *ᵥ x σ + v σ) := by
    intro s hs
    refine (hx s hs).trans (congrArg (x 0 + ·) (intervalIntegral.integral_congr fun σ hσ => ?_))
    rw [Set.uIcc_of_le hs.1] at hσ
    simp only [hv, hwu σ ⟨hσ.1, hσ.2.trans hs.2⟩]
  -- 2. what the input adds within a step
  have hnorm : ‖M‖ ≤ toReal (MatExp.normUpperBound A.matInterval) :=
    (Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ hM)).trans
      (MatExp.norm_absMax_le_normUpperBound _)
  have hP : ∀ (s : List ℝ) (k : ℕ), s.length = k →
      (s.map fun _ => r • M).prod = (r • M) ^ k := fun s k hs => by
    rw [List.map_const', List.prod_replicate, hs]
  obtain ⟨X, hX, hrem⟩ := hS'.rem_subset
  have hadd : ∀ a, 0 ≤ a → a + r ≤ H → ∀ s ∈ Set.Icc 0 r, ∃ z : Vec ℝ n,
      x (a + s) = exp (s • M) *ᵥ x a + z ∧
        (∃ τ ∈ I.trans.toSet, ∃ κ ∈ I.correction.toSet, ∃ τ' ∈ I.trans.toSet,
          ∃ p ∈ I.input.toSet, z = (s / r) • τ + κ + (p - τ')) ∧
        (s = r → z ∈ I.input.toSet) := by
    intro a ha haH s hs
    -- superposition, and the input solution of the part from the origin
    obtain ⟨z, hzc, hz, hxz⟩ := Real.MatExp.exists_run_from_zero M hvi hxc hxv ha hr.le haH
    have h := LinParamSys.mem_inputSeriesFloat (A := fun _ => M) (u := fun σ => w (a + σ))
      (x := z) hr (fun _ _ _ _ => intervalIntegrable_const) (fun _ => hnorm)
      (fun k hk s hs => by rw [hP s _ hs]; exact hS'.zono_mem k hk)
      (fun k hk s hs => by rw [hP s _ hs]; exact hS'.int_mem k hk)
      (by have := hS'.two_le; omega) ⟨X, fun _ => hX, hrem⟩
      (fun b d => by simpa using (hwi (a + b) (a + d)).comp_add_left a) hU0
      (fun s _ => hwU _) hzc hz I hI
    exact ⟨z s, hxz s hs, h.1 s hs, fun hsr => hsr ▸ h.2⟩
  -- 3. a step maps the sets
  have hnext : ∀ (Z : Zonotope (Vec 𝕋 n)) (a : ℝ), 0 ≤ a → a + r ≤ H → x a ∈ Z.toSet →
      x (a + r) ∈ ((Reduce.reduce (Plus.plus (S.endFloat Z) I.input.materialise)
        ρ).materialise).toSet := by
    intro Z a ha haH hxa
    obtain ⟨z, hxz, -, hz⟩ := hadd a ha haH r ⟨hr.le, le_rfl⟩
    rw [hxz, Zonotope.materialise_eq, Zonotope.materialise_eq]
    exact aux_reduce ρ (aux_add (hS'.endFloat_outer hxa) (hz rfl))
  have hstep : ∀ i : ℕ, i < N → ((i : ℝ) + 1) * r ≤ H := fun i hi => by
    rw [← hNr]
    have : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hi
    gcongr
  rw [List.getElem_iterate]
  -- 4. the induction over the steps
  induction j with
  | zero =>
    have h1 := hstep 0 hj
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul] at h1 ⊢
    refine ⟨?_, fun t ht => ?_⟩
    · have h := hnext X₀ 0 le_rfl (by linarith) hx0
      rw [zero_add] at h
      simpa only [Function.iterate_zero, id, Zonotope.materialise_eq] using h
    · obtain ⟨z, hxz, ⟨τ, hτ, κ, hκ, τ', hτ', p, hp, hz⟩, -⟩ := hadd 0 le_rfl (by linarith) t ht
      have h0 : 0 ≤ t / r := div_nonneg ht.1 hr.le
      have h1 : t / r ≤ 1 := (div_le_one hr).mpr ht.2
      simp only [Function.iterate_zero, id, Zonotope.materialise_eq]
      -- the segment to the end that the constant input moved
      have hy : exp (r • M) *ᵥ x 0 + τ ∈ (Plus.plus (S.endFloat X₀) I.trans).toSet :=
        aux_add (hS'.endFloat_outer hx0) hτ
      have hover := hS'.overFloat_outer hx0 hy h0 h1
      rw [smul_smul, div_mul_cancel₀ _ hr.ne', add_sub_cancel_left] at hover
      -- the chord starts in minus the constant part
      have hneg : -τ' ∈ (Zonotope.mtimes (fun i j => if i = j then neg one else zero)
          I.trans).toSet := by
        have h := Zonotope.mtimes_outer (fun i j => if i = j then neg one else zero : Mat 𝕋 n n)
          I.trans (Set.mem_image_of_mem _ hτ')
        have hmat : toRealMat (fun i j => if i = j then neg one else zero : Mat 𝕋 n n) = -1 := by
          funext i j
          rw [Matrix.neg_apply, Matrix.one_apply]
          show toReal (if i = j then neg (one : 𝕋) else zero) = _
          split_ifs <;> simp [toReal_neg, toReal_one, toReal_zero]
        rwa [hmat, Matrix.neg_mulVec, Matrix.one_mulVec] at h
      have hsum : x t = exp (t • M) *ᵥ x 0 + (t / r) • τ + κ + -τ' + p := by
        rw [zero_add] at hxz
        rw [hxz, hz]
        abel
      rw [hsum]
      exact aux_reduce ρ (aux_add (aux_add (aux_add hover hκ) hneg) hp)
  | succ j ih =>
    obtain ⟨htp, hti⟩ := ih (by rw [List.length_iterate]; omega) (by omega)
    have h1 := hstep (j + 1) hj
    -- the sets before, mapped
    have hj0 : (0:ℝ) ≤ (j : ℝ) * r := by positivity
    rw [Function.iterate_succ_apply']
    push_cast at h1 ⊢
    refine ⟨?_, fun t ht => ?_⟩
    · have h := hnext _ (((j : ℝ) + 1) * r) (by positivity) (by linarith) htp
      rwa [show ((j : ℝ) + 1) * r + r = ((j : ℝ) + 1 + 1) * r by ring] at h
    · have h := hnext _ (t - r) (by linarith [ht.1]) (by linarith [ht.2])
        (hti (t - r) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [sub_add_cancel] at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
