module

public import CORALean.ContDynamics.LinParamSys.Theorems.ExtendedStepOuter
public import CORALean.ContDynamics.LinParamSys.Theorems.MemExtendFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.MemMatZonoTimesFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.StepSeriesFloatEncloses
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormUpperBoundFloat
public import CORALean.ContDynamics.NonlinParamSys.NonlinParamSys
public import CORALean.ContDynamics.NonlinParamSys.Theorems.LinearizeParamFloatMem
public import CORALean.ContDynamics.NonlinParamSys.Theorems.ParamStepFloatRemainder
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.NonlinearSys.Theorems.IsTrajectoryMemOfFixedPoint
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains
public import CORALean.ContSet.Interval.Real.Theorems.NormLeAbsMax
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterZeroMem

@[expose] public section

/-!
# The step of a nonlinear parametric system holds every run at a constant parameter

At its parameter `p` the run obeys `x' = M (x - x✱) + q + B (u - u✱) + ρ`, `[M q]` and `B` from
the sets of the linearization and `ρ` the remainder. A run whose remainder is within the guess
stays in a set over which the remainder is within the guess, so (`IsTrajectory.mem_of_fixedPoint`)
the run stays in it, and its remainder is the one found there.

## Inputs
* `prec` – precision of the elementary functions
* `f` – expression trees of the field
* `sys` – system
* `U` – set of the inputs
* `P` – box of the parameters
* `R` – start set
* `r` – step
* `k` – intermediate order
* `η` – Taylor order
* `enlarge` – factor of the guess
* `fuel` – number of passes
* `err` – error of the step before

## Hypotheses
* `hsys` – the trees are the field of the system

## Conclusion
* every run at one parameter lies over the step in the first set and at its end in the second
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike MeasureTheory
open scoped Matrix Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A sum of members of two zonotopes. -/
private theorem aux_add {Z₁ Z₂ : Zonotope (Vec 𝕋 n)} {a b : Vec ℝ n} (ha : a ∈ Z₁.toSet)
    (hb : b ∈ Z₂.toSet) : a + b ∈ (Plus.plus Z₁ Z₂).toSet :=
  Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add ha hb)

omit [ToRat 𝕋] [SoundFloatArithmetic 𝕋] in
/-- What the loop returns: the remainder over the set of a guess that holds it. -/
private theorem aux_loop {added : Vec 𝕋 n → Option (Zonotope (Vec 𝕋 n))}
    {remainder : Interval (Vec 𝕋 n) → Option (Vec 𝕋 n)} {over : Zonotope (Vec 𝕋 n)}
    {enlarge : 𝕋} [SoundFloatArithmetic 𝕋] : -- --- CONCL ---
    ∀ (fuel : ℕ) (err : Vec 𝕋 n),
    ∀ l ∈ NonlinParamSys.step_errorLoop added remainder over enlarge fuel err,
      ∃ guess, ∃ E ∈ added guess, l ∈ remainder (Plus.plus over E).interval ∧
        ∀ i, toReal (l i) ≤ toReal (guess i) := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero => intro err l hl; cases hl
  | succ fuel ih =>
    intro err l hl
    simp only [NonlinParamSys.step_errorLoop, Option.mem_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hl
    obtain ⟨E, hE, l', hl', h⟩ := hl
    split_ifs at h with hle
    · rw [Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨_, E, hE, hl', fun i => toReal_le_of_le (hle i)⟩
    · exact ih _ l h

/-- The linear step around `x✱`: a run whose field is `M (x - x✱) + q₀` plus an input in the box of
`W` and the errors lies in the sets that the errors `e` give. -/
private theorem aux_linear {S : LinParamSys.StepSeries 𝕋 (n + 1)} {normA r : 𝕋} {xs : Vec 𝕋 n}
    {R W : Zonotope (Vec 𝕋 n)} {M : Mat ℝ n n} {q₀ : Vec ℝ n} {M' : Mat ℝ (n + 1) (n + 1)}
    (hM' : M' = Fin.append (fun i => Fin.append (M i) fun _ : Fin 1 => q₀ i)
      (fun _ : Fin 1 => fun _ => 0))
    (h : S.Encloses (toReal r • M')) (hr : 0 < toReal r) (hnorm : ‖M'‖ ≤ toReal normA)
    (hW0 : (0 : Vec ℝ n) ∈ W.toSet) {x g : ℝ → Vec ℝ n} (hx0 : x 0 ∈ R.toSet)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 (toReal r))))
    (hgW : ∀ t ∈ Set.Icc 0 (toReal r), g t - M *ᵥ (x t - toRealVec xs) - q₀ ∈ W.toSet)
    (hxc : ContinuousOn x (Set.Icc 0 (toReal r)))
    (hx : ∀ t ∈ Set.Icc 0 (toReal r), x t = x 0 + ∫ s in (0:ℝ)..t, g s) : -- --- CONCL ---
    ∀ I ∈ S.inputFloat normA r (LinParamSys.extendFloat W zero),
      let Z := (LinParamSys.extendFloat (Plus.plus R (Zonotope.point (-xs))) one).materialise
      let last := (S.endFloat Z).materialise
      let E := I.project (Fin.castAdd 1 : Fin n → _)
      (∀ t ∈ Set.Icc 0 (toReal r), x t - toRealVec xs ∈ (Plus.plus
        ((S.overFloat Z last).project (Fin.castAdd 1 : Fin n → _)).materialise E).toSet) ∧
      x (toReal r) - toRealVec xs ∈ (Plus.plus
        (last.project (Fin.castAdd 1 : Fin n → _)) E).toSet := by -- --- PROOF ---
  intro I hI Z last E
  have hyc : ContinuousOn (fun s => x s - toRealVec xs) (Set.Icc 0 (toReal r)) :=
    hxc.sub continuousOn_const
  have hy0 : x 0 - toRealVec xs ∈ (Plus.plus R (Zonotope.point (-xs))).toSet := by
    rw [sub_eq_add_neg]
    refine aux_add hx0 ?_
    have e : toRealVec (-xs) = -toRealVec xs := by
      funext i; exact toReal_neg _
    rw [Zonotope.toSet_point, Set.mem_singleton_iff]
    exact e.symm
  have hm : AEStronglyMeasurable (fun t => g t - M *ᵥ (x t - toRealVec xs) - q₀)
      (volume.restrict (Set.Icc 0 (toReal r))) := by
    refine (hgm.sub (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc)).sub
      aestronglyMeasurable_const
    exact (Matrix.mulVecLin M).continuous_of_finiteDimensional.comp_continuousOn hyc
  -- the step of the extended matrix
  obtain ⟨hov, a, ha, z, hz, hend⟩ := h.extendedStep_outer hM' hr hnorm hW0 hy0 hm hgW hyc
    (fun t ht => by
      show x t - toRealVec xs = x 0 - toRealVec xs + _
      rw [hx t ht, add_sub_right_comm]
      refine congrArg _ (intervalIntegral.integral_congr fun s _ => ?_)
      show g s = M *ᵥ (x s - toRealVec xs) + q₀ + (g s - M *ᵥ (x s - toRealVec xs) - q₀)
      abel) I hI
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨a, ha, z, hz, hxt⟩ := hov t ht
    rw [hxt]
    exact aux_add (by rw [Zonotope.materialise_eq]; exact ha) hz
  · rw [hend]
    exact aux_add ha hz


-- =======================================  MAIN THEOREM  ======================================= --

-- one proof over every `let` of the algorithm
set_option maxHeartbeats 400000 in
theorem NonlinParamSys.dynModelFloat_paramStepFloat_outer {prec : ℕ} {f : Fin n → DynExpr 𝕋}
    {sys : NonlinParamSys n m q}
    (hsys : ∀ x u p, sys.f x u p = fun i => (f i).eval x (Fin.append u p))
    (U : Zonotope (Vec 𝕋 m)) (P : Interval (Vec 𝕋 q)) (r : 𝕋) (k η : ℕ) (enlarge : 𝕋)
    (fuel : ℕ) (R : Zonotope (Vec 𝕋 n)) (err : Vec 𝕋 n) : -- --- CONCL ---
    ∀ Rs ∈ NonlinParamSys.paramStepFloat (NonlinearSys.dynModelFloat prec n (m + q) f) U P r k η
        enlarge fuel R err,
      ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {p : Vec ℝ q} {y : ℝ → Vec ℝ sys.r},
        sys.IsConstTrajectory (S := ExactSet) (Set.Icc 0 (toReal r)) R.toSet U.toSet P.toSet
          x u p y →
        (∀ t ∈ Set.Icc 0 (toReal r), x t ∈ Rs.1.toSet) ∧ x (toReal r) ∈ Rs.2.1.toSet
          := by -- --- PROOF ---
  intro Rs hRs x u p y traj
  simp only [NonlinParamSys.paramStepFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hRs
  obtain ⟨⟨xs, L⟩, hL, S, hS, l, hl, E, hE, rfl⟩ := hRs
  dsimp only at hS hl hE
  set A := (LinParamSys.extendMatFloat L.1).materialiseMat with hA
  set W := (LinParamSys.matZonoTimesFloat L.2 (Recenter.recenter U)).materialise with hW
  obtain ⟨hr, hEnc⟩ := LinParamSys.stepSeriesFloat_encloses A r k η S hS
  -- 1. the linearization at the parameter of the run
  have hp : p ∈ P.toSet := traj.param
  obtain ⟨hMq, hB⟩ := NonlinParamSys.linearizeParamFloat_mem _ hL p hp
  set M : Mat ℝ n n := fun i j => ((f i).diff n j).eval (toRealVec xs)
    (Fin.append (toRealVec U.c) p) with hM
  set q₀ : Vec ℝ n := fun i => (f i).eval (toRealVec xs) (Fin.append (toRealVec U.c) p) with hq₀
  set B : Mat ℝ n m := fun i j => ((f i).diff n (n + (j : ℕ))).eval (toRealVec xs)
    (Fin.append (toRealVec U.c) p) with hBdef
  obtain ⟨M', hM'⟩ : ∃ M' : Mat ℝ (n + 1) (n + 1), M' = Fin.append
    (fun i => Fin.append (M i) fun _ : Fin 1 => q₀ i) (fun _ : Fin 1 => fun _ => 0) := ⟨_, rfl⟩
  have hMA : M' ∈ A.toSet := by
    rw [hA, Zonotope.materialiseMat_eq, hM']
    exact LinParamSys.mem_extendMatFloat hMq
  have hS' := hEnc M' hMA
  have hnorm : ‖M'‖ ≤ toReal (MatExp.normUpperBound A.matInterval) :=
    (Real.Interval.norm_le_absMax (Zonotope.matInterval_contains _ hMA)).trans
      (MatExp.norm_absMax_le_normUpperBound _)
  -- 2. the inputs with an error of at most `e`
  have hWu : ∀ v ∈ U.toSet, B *ᵥ (v - toRealVec U.c) ∈ W.toSet := fun v hv => by
    rw [hW, Zonotope.materialise_eq]
    exact LinParamSys.mem_matZonoTimesFloat _ _ hB (Zonotope.sub_center_mem_recenter hv)
  have hbox : ∀ (e : Vec 𝕋 n) (ρ : Vec ℝ n), (∀ i, |ρ i| ≤ toReal (e i)) →
      ρ ∈ ((⟨-e, e⟩ : Interval (Vec 𝕋 n)).zonotope).toSet := fun e ρ hρ =>
    Interval.zonotope_contains _ fun i => by
      show toReal (neg (e i)) ≤ ρ i ∧ ρ i ≤ toReal (e i)
      rw [toReal_neg]
      exact abs_le.mp (hρ i)
  have hW0 : ∀ e : Vec 𝕋 n, (∀ i, 0 ≤ toReal (e i)) → (0 : Vec ℝ n)
      ∈ (Plus.plus W (⟨-e, e⟩ : Interval (Vec 𝕋 n)).zonotope).toSet := fun e he => by
    have h0 : (0 : Vec ℝ n) ∈ W.toSet := by
      rw [hW, Zonotope.materialise_eq]
      have h := LinParamSys.mem_matZonoTimesFloat L.2 (Recenter.recenter U) hB
        (Zonotope.zero_mem_recenter U)
      rwa [Matrix.mulVec_zero] at h
    have h := aux_add h0 (hbox e 0 fun i => by simpa using he i)
    rwa [add_zero] at h
  -- 3. the guess of the loop and the remainder over its set
  obtain ⟨guess, Eg, hEg, hrem, hle⟩ := aux_loop fuel err l hl
  simp only [Option.mem_def, Option.map_eq_some_iff] at hEg hE
  obtain ⟨Ig, hIg, rfl⟩ := hEg
  obtain ⟨I, hI, rfl⟩ := hE
  obtain ⟨⟨X, V, hdom, hX, hV⟩, hl0, hdist⟩ := NonlinParamSys.paramStepFloat_remainder l hrem
  set over := (((S.overFloat (LinParamSys.extendFloat (Plus.plus R (Zonotope.point (-xs)))
    one).materialise (S.endFloat (LinParamSys.extendFloat (Plus.plus R (Zonotope.point (-xs)))
      one).materialise).materialise)).project (Fin.castAdd 1 : Fin n → Fin (n + 1))).materialise
    with hover
  set K : Set (Vec ℝ n) := {w | w - toRealVec xs
    ∈ (Plus.plus over (Ig.project (Fin.castAdd 1))).toSet} with hK
  -- the field at a state of `K`, split into the linearization and the remainder
  have hsplit : ∀ w ∈ K, ∀ v ∈ U.toSet, ∀ e : Vec 𝕋 n, (∀ i, toReal (l i) ≤ toReal (e i)) →
      sys.f w v p - M *ᵥ (w - toRealVec xs) - q₀
        ∈ (Plus.plus W (⟨-e, e⟩ : Interval (Vec 𝕋 n)).zonotope).toSet := by
    intro w hw v hv e he
    have hd := hdist w (Zonotope.interval_contains _ hw) v hv p hp
    have hsum : sys.f w v p - M *ᵥ (w - toRealVec xs) - q₀ = B *ᵥ (v - toRealVec U.c)
        + (sys.f w v p - (q₀ + M *ᵥ (w - toRealVec xs) + B *ᵥ (v - toRealVec U.c))) := by abel
    rw [hsum]
    refine aux_add (hWu v hv) (hbox e _ fun i => le_trans (le_of_eq ?_) ((hd i).trans (he i)))
    rw [hsys]
    rfl
  -- 4. a run whose remainder is within the guess lies in `K`, so the run does
  set T : NonlinearSys n m := ⟨fun w v => sys.f w v p, sys.r, fun w v => sys.g w v p⟩ with hT
  have trajT : T.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal r)) R.toSet U.toSet x u y :=
    ⟨traj.init, traj.input, traj.meas, traj.integrable, traj.cont, traj.flow, traj.output⟩
  set Wg := Plus.plus W (⟨-guess, guess⟩ : Interval (Vec 𝕋 n)).zonotope with hWg
  have hWg0 : (0 : Vec ℝ n) ∈ Wg.toSet := hW0 guess fun i => (hl0 i).trans (hle i)
  -- the field of the trees is Lipschitz in the state a little beyond the box
  obtain ⟨δ, hδ, C, hC0, hC⟩ := (NonlinearSys.dynModelFloat_encloses (p := prec) (f := f)
    (sys := ⟨fun w v => fun i => (f i).eval w v, 0, fun _ _ => 0⟩)
      fun _ _ => rfl).lipschitz_near X V hdom
  have hKX : K ⊆ X.toSet := fun w hw => hX w (Zonotope.interval_contains _ hw)
  have hxK : ∀ t ∈ Set.Icc 0 (toReal r), x t ∈ K := by
    refine NonlinearSys.IsTrajectory.mem_of_fixedPoint (sys := T) hr.le (K := K)
      (V := (q₀ + ·) '' Wg.toSet) (N := Metric.thickening δ X.toSet) M (toRealVec xs)
      ((Zonotope.isCompact_toSet Wg).image (continuous_const.add continuous_id)).isBounded
      ⟨_, Set.mem_image_of_mem _ hWg0⟩ ?_ hδ
      (fun w hw z hz => Metric.mem_thickening_iff.mpr ⟨w, hKX hw, hz⟩) hC0 ?_ ?_ ?_ trajT
    · exact (Zonotope.isCompact_toSet _).isClosed.preimage
        (continuous_id.sub continuous_const)
    · intro w hw w' hw' v hv
      have h := hC w hw w' hw' (Fin.append v p) (hV v hv p hp)
      simpa only [hT, hsys] using h
    · -- a dominated run is one of the linear step under the guess
      intro m' sys' U' x' u' y' traj' hV' t ht
      refine (aux_linear hM' hS' hr hnorm hWg0 traj'.init traj'.meas (fun s hs => ?_) traj'.cont
        traj'.flow Ig hIg).1 t ht
      obtain ⟨w, hw, he⟩ := hV' s hs
      rw [← he]
      show q₀ + w - q₀ ∈ _
      rwa [add_sub_cancel_left]
    · intro w hw v hv
      exact ⟨_, hsplit w hw v hv guess hle, add_sub_cancel _ _⟩
  -- 5. the remainder of the run is the one found over `K`
  obtain ⟨hti, htp⟩ := aux_linear hM' hS' hr hnorm (hW0 l hl0) traj.init traj.meas
    (fun s hs => hsplit _ (hxK s hs) _ (traj.input s hs) l fun _ => le_rfl) traj.cont traj.flow I hI
  have hback : ∀ {Y : Zonotope (Vec 𝕋 n)} {w : Vec ℝ n}, w - toRealVec xs ∈ Y.toSet →
      w ∈ (Plus.plus Y (Zonotope.point xs)).toSet := fun {Y w} hw => by
    have h := aux_add hw (show toRealVec xs ∈ (Zonotope.point xs).toSet by
      rw [Zonotope.toSet_point, Set.mem_singleton_iff])
    rwa [sub_add_cancel] at h
  exact ⟨fun t ht => hback (hti t ht), hback htp⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
