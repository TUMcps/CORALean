module

public import CORALean.ContDynamics.NonlinDASys.Operations.LinReachLoopFloat
public import CORALean.ContDynamics.NonlinDASys.Theorems.AlgBoundFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopAtFloatOuterOfLe
public import CORALean.ContDynamics.NonlinearSys.Theorems.StatesToInputsFloatEncloses
public import CORALean.ContSet.Zonotope.Float.Theorems.CartProdExact

@[expose] public section

/-!
# One float step holds every solution of a differential-algebraic system

While the deviation `w` of the algebraic variables is in the box guessed, the state is a run of the
ordinary system with the input `(w, u)`, so it is in the step's sets and `w` in the bound over them,
strictly inside the guess (`algBoundFloat_mem`). `w` is continuous and inside at the start, so it
never leaves. The solution is given: that one exists is not claimed. The relation at the start says
which branch of the constraint it is on, and `y` is asked to be continuous, as for a system of
index 1 under a continuous input.

## Inputs
* `fm` – float model of `(f, g)` over `(x, y)`
* `sys` – differential-algebraic system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the guesses, CORA's `1.1`
* `floor` – least radius added to the guess of `w`
* `fuel` – iteration bound of both loops
* `P` – point and matrices of the linearization
* `R` – start zonotope
* `rel` – relation of the algebraic variables at the start
* `errX` – the last step's bound of the abstraction error
* `errY` – the last step's bound of `w`

## Hypotheses
* `h` – the model encloses the stacked field

## Conclusion
* the step is positive, and every solution on a part of it that starts in `R` with the relation
  `rel` is in the sets returned, with the relation returned
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix MeasureTheory

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The deviation of the algebraic variables from the linearization. -/
private noncomputable def aux_dev (P : NonlinDASys.LoopPoint 𝕋 n p) (x : Vec ℝ n) (y : Vec ℝ p) :
    Vec ℝ p :=
  y - toRealVec P.ys + toRealMat P.S *ᵥ (x - toRealVec P.xs)

omit [ToRat 𝕋] in
/-- A point of a box is within its magnitude. -/
private theorem aux_mag {k : ℕ} {I : Interval (Vec 𝕋 k)} {v : Vec ℝ k} (hv : v ∈ I.toSet)
    (i : Fin k) : |v i| ≤ toReal (I.normMag i) := by
  obtain ⟨h1, h2⟩ := Interval.mem_vec_iff.mp hv i
  rw [Interval.normMag, toReal_maximum, toReal_absolute, toReal_absolute]
  exact abs_le_max_abs_abs h1 h2

omit [ToRat 𝕋] in
/-- A vector within `a` is in the box `[-a, a]`. -/
private theorem aux_box {k : ℕ} {a : Vec 𝕋 k} {v : Vec ℝ k} (hv : ∀ i, |v i| ≤ toReal (a i)) :
    v ∈ (⟨-a, a⟩ : Interval (Vec 𝕋 k)).toSet := by
  refine Interval.mem_vec_iff.mpr fun i => ?_
  show toReal (neg (a i)) ≤ v i ∧ v i ≤ toReal (a i)
  rw [toReal_neg]
  exact abs_le.mp (hv i)

omit [ToRat 𝕋] in
/-- The box of the deviation at the start. -/
private theorem aux_start {P : NonlinDASys.LoopPoint 𝕋 n p} {rel : NonlinDASys.AlgRelation 𝕋 n p}
    {X : Interval (Vec 𝕋 n)} {x : Vec ℝ n} {y : Vec ℝ p} (hx : x ∈ X.toSet)
    (hr : rel.Holds x y) : -- --- CONCL ---
    aux_dev P x y ∈ (NonlinDASys.step_startBox P rel X).toSet := by -- --- PROOF ---
  have hsplit : aux_dev P x y = (y - toRealVec rel.ys + toRealMat rel.S *ᵥ
      (x - toRealVec rel.xs) + (toRealVec rel.ys + toRealVec (-P.ys))) +
        (toRealMat P.S *ᵥ (toRealVec rel.xs + toRealVec (-P.xs)) +
          (toRealMat P.S + toRealMat (-rel.S)) *ᵥ (x + toRealVec (-rel.xs))) := by
    rw [aux_dev, toRealVec_neg, toRealVec_neg, toRealVec_neg, toRealMat_neg, Matrix.add_mulVec,
      Matrix.neg_mulVec]
    simp only [← sub_eq_add_neg, Matrix.mulVec_sub]
    abel
  have hpv : ∀ {k : ℕ} (v : Vec 𝕋 k), toRealVec v ∈ (Interval.point v).toSet := fun v =>
    Interval.mem_point (α := Vec 𝕋 _) v
  have hpm : ∀ {k l : ℕ} (M : Mat 𝕋 k l), toRealMat M ∈ (Interval.point M).toSet := fun M =>
    Interval.mem_point (α := Mat 𝕋 _ _) M
  -- term by term, as the box is computed
  rw [hsplit]
  simp only [NonlinDASys.step_startBox, Interval.materialise_eq, Interval.materialiseMat_eq]
  refine Interval.plus_outer _ _ (Set.add_mem_add (Interval.plus_outer _ _ (Set.add_mem_add hr
    (Interval.plus_outer _ _ (Set.add_mem_add (hpv _) (hpv _))))) (Interval.plus_outer _ _
      (Set.add_mem_add (Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr
        ⟨_, hpm P.S, _, Interval.plus_outer _ _ (Set.add_mem_add (hpv _) (hpv _)), rfl⟩))
        (Interval.mtimesIntervalMat_outer _ _ (Set.mem_iUnion₂.mpr
          ⟨_, Interval.matPlus_outer _ _ (hpm P.S) (hpm (-rel.S)), _,
            Interval.plus_outer _ _ (Set.add_mem_add hx (hpv _)), rfl⟩)))))

/-- A continuous function within `a` at `0` that is within `a` on `[0, t]` as soon as it is at most
`a` there, never reaches `a`. -/
private theorem aux_never_reaches {k : ℕ} {T : ℝ} {w : ℝ → Vec ℝ k} {a : Vec ℝ k}
    (hw : ContinuousOn w (Set.Icc 0 T)) (h₀ : ∀ i, |w 0 i| < a i)
    (hstep : ∀ t ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t, ∀ i, |w s i| ≤ a i) →
      ∀ i, |w t i| < a i) : -- --- CONCL ---
    ∀ t ∈ Set.Icc 0 T, ∀ i, |w t i| < a i := by -- --- PROOF ---
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hcon
  have hwi : ∀ i, ContinuousOn (fun t => |w t i|) (Set.Icc 0 T) := fun i =>
    ((continuous_apply i).comp_continuousOn hw).abs
  -- the times at which some component reaches `a`, a compact set with a first time `t`
  set B : Set ℝ := ⋃ i, Set.Icc 0 T ∩ (fun t => |w t i|) ⁻¹' Set.Ici (a i)
  have hB : IsCompact B := isCompact_iUnion fun i =>
    isCompact_Icc.of_isClosed_subset ((hwi i).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) Set.inter_subset_left
  obtain ⟨t, htB, hmin⟩ := hB.exists_isLeast ⟨t₁, Set.mem_iUnion.mpr ⟨i₁, ht₁, hi₁⟩⟩
  obtain ⟨i, ht, hti⟩ := Set.mem_iUnion.mp htB
  have hbefore : ∀ s ∈ Set.Ico 0 t, ∀ j, |w s j| ≤ a j := fun s hs j => by
    by_contra hc
    exact absurd (hmin (Set.mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans ht.2⟩, (not_le.mp hc).le⟩))
      (not_le.mpr hs.2)
  have hpos : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
    subst h0
    exact absurd (h₀ i) (not_lt.mpr hti)
  -- up to `t`, by continuity, all are at most `a`, so none reaches it
  have hclos : closure (Set.Ico 0 t) = Set.Icc 0 t := closure_Ico hpos.ne
  have hsub : closure (Set.Ico 0 t) ⊆ Set.Icc 0 T := hclos ▸ Set.Icc_subset_Icc_right ht.2
  refine absurd (hstep t ht (fun s hs j => ?_) i) (not_lt.mpr hti)
  exact le_on_closure (fun s hs => hbefore s hs j) ((hwi j).mono hsub) continuousOn_const
    (hclos ▸ hs)

/-- The passes: a step whose sets hold every solution that starts in `R` with the deviation within
`s`. -/
private theorem aux_loop {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m}
    {sys : NonlinDASys n p m} (h : fm.Encloses sys.stacked) {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge floor : 𝕋} {passes : ℕ}
    {P : NonlinDASys.LoopPoint 𝕋 n p} {R : Zonotope (Vec 𝕋 n)} {errX : Vec 𝕋 n}
    {s : Vec 𝕋 p} : -- --- CONCL ---
    ∀ (fuel : ℕ) (e : Vec 𝕋 p),
      ∀ res ∈ NonlinDASys.step_algLoop fm U options enlarge floor passes P R errX s fuel e,
      0 < toReal options.Δt ∧ ∀ {T : ℝ} {x : ℝ → Vec ℝ n} {y : ℝ → Vec ℝ p} {u : ℝ → Vec ℝ m}
        {z : ℝ → Vec ℝ sys.q}, 0 ≤ T → T ≤ toReal options.Δt →
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U.toSet x y u z →
        ContinuousOn y (Set.Icc 0 T) → (∀ i, |aux_dev P (x 0) (y 0) i| ≤ toReal (s i)) →
        (∀ t ∈ Set.Icc 0 T, x t ∈ res.Rti.toSet ∧ res.rel.Holds (x t) (y t)) ∧
          (T = toReal options.Δt → x T ∈ res.Rtp.toSet) := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero => intro e res hres; simp [NonlinDASys.step_algLoop] at hres
  | succ fuel ih =>
    intro e res hres
    simp only [NonlinDASys.step_algLoop, Option.bind_eq_bind, Interval.materialise_eq,
      Zonotope.materialise_eq, Option.mem_def, Option.bind_eq_some_iff] at hres
    obtain ⟨⟨Rti, Rtp, err⟩, hS, K, hK, hres⟩ := hres
    split_ifs at hres with hacc
    swap
    · exact ih _ res hres
    rw [Option.some.injEq] at hres
    subst hres
    set a := NonlinDASys.step_applied enlarge floor e
    -- the ordinary system in the state, with the inputs `(w, u)`
    let sys' : NonlinearSys n (p + m) :=
      { f := fun x v i => (sys.reducedAt P).f (Fin.append x fun j => v (Fin.castAdd m j))
          (fun j => v (Fin.natAdd p j)) (Fin.castAdd p i)
        q := 0
        g := fun _ _ => 0 }
    have he : (NonlinDASys.algModel fm P).statesToInputs.Encloses sys' :=
      (h.algModel P).statesToInputs fun _ _ => rfl
    obtain ⟨hΔ, hout⟩ := he.linReachLoopAtFloat_outer_of_le _ _ _ hS
    refine ⟨hΔ, fun {T x y u z} hT0 hTΔ traj hy hs => ?_⟩
    set w : ℝ → Vec ℝ p := fun t => aux_dev P (x t) (y t) with hwd
    have hwc : ContinuousOn w (Set.Icc 0 T) :=
      (hy.sub continuousOn_const).add ((Continuous.matrix_mulVec continuous_const
        continuous_id).comp_continuousOn (traj.cont.sub continuousOn_const))
    -- on the solution, the field of the ordinary system is that of the state
    have hfield : ∀ t ∈ Set.Icc 0 T, sys'.f (x t) (Fin.append (w t) (u t)) =
        sys.f (x t) (y t) (u t) := by
      intro t ht
      have hyt : toRealVec P.ys - toRealMat P.S *ᵥ (x t - toRealVec P.xs) + w t = y t := by
        simp only [hwd, aux_dev]; abel
      funext i
      simp only [sys', NonlinDASys.reducedAt, Fin.append_left, Fin.append_right]
      rw [hyt, traj.constraint t ht]
      simp
    -- as long as the deviation is in the guess, the state is a run of the ordinary system
    have hrun : ∀ τ ∈ Set.Icc 0 T, (∀ t ∈ Set.Icc 0 τ, ∀ i, |w t i| ≤ toReal (a i)) →
        (∀ t ∈ Set.Icc 0 τ, x t ∈ Rti.toSet) ∧
          (τ = toReal options.Δt → x τ ∈ Rtp.toSet) := by
      intro τ hτ hin
      have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hτ.2
      have hwin : ∀ t ∈ Set.Icc 0 τ, Set.uIcc 0 t ⊆ Set.Icc 0 T := fun t ht => by
        rw [Set.uIcc_of_le ht.1]
        exact (Set.Icc_subset_Icc_right ht.2).trans hsub
      refine hout (u := fun t => Fin.append (w t) (u t)) (y := fun _ => 0) hτ.1
        (hτ.2.trans hTΔ) ⟨traj.init, fun t ht => ?_, ?_, fun t ht => ?_, traj.cont.mono hsub,
          fun t ht => ?_, fun _ _ => rfl⟩
      -- the input is in its set, and the integral is that of the solution
      · show Fin.append (w t) (u t) ∈ (Zonotope.cartProd _ U).toSet
        rw [Zonotope.cartProd_exact]
        exact ⟨(w t, u t), ⟨Interval.zonotope_contains _ (aux_box (hin t ht)),
          traj.input t (hsub ht)⟩, rfl⟩
      · exact (traj.meas.mono_measure (Measure.restrict_mono hsub le_rfl)).congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (hfield t (hsub ht)).symm)
      · exact (intervalIntegrable_congr fun s hs => hfield s
          (hwin t ht (Set.uIoc_subset_uIcc hs))).mpr (traj.integrable t (hsub ht))
      · rw [traj.flow t (hsub ht)]
        congr 1
        exact (intervalIntegral.integral_congr fun s hs => hfield s (hwin t ht hs)).symm
    -- and then the deviation is in the bound over the states found
    have hbound : ∀ τ ∈ Set.Icc 0 T, (∀ t ∈ Set.Icc 0 τ, ∀ i, |w t i| ≤ toReal (a i)) →
        w τ ∈ K.toSet := fun τ hτ hin =>
      h.algBoundFloat_mem (Zonotope.interval_contains Rti
        ((hrun τ hτ hin).1 τ ⟨hτ.1, le_rfl⟩)) (aux_box (hin τ ⟨hτ.1, le_rfl⟩))
        (Zonotope.interval_contains U (traj.input τ hτ)) (traj.constraint τ hτ) K hK
    -- so it never reaches the end of the guess
    have hall := aux_never_reaches (a := fun i => toReal (a i)) hwc
      (fun i => (hs i).trans_lt (toReal_lt_of_ltStrict (hacc i).1)) fun τ hτ hin i =>
        (aux_mag (hbound τ hτ hin) i).trans_lt (toReal_lt_of_ltStrict (hacc i).2)
    have hle : ∀ τ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 τ, ∀ i, |w t i| ≤ toReal (a i) :=
      fun τ hτ t ht i => (hall t ⟨ht.1, ht.2.trans hτ.2⟩ i).le
    exact ⟨fun t ht => ⟨(hrun t ht (hle t ht)).1 t ⟨ht.1, le_rfl⟩, hbound t ht (hle t ht)⟩,
      (hrun T ⟨hT0, le_rfl⟩ (hle T ⟨hT0, le_rfl⟩)).2⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every solution on `[0, T]`, `T ≤ Δt`, from `R` with the relation `rel`, `y` continuous, is in
the sets of the step with the relation of the step, and in the end set at `T = Δt`. -/
theorem NonlinDASys.linReachLoopFloat_outer {fm : NonlinearSys.FloatHessModel 𝕋 (n + p) m}
    {sys : NonlinDASys n p m} (h : fm.Encloses sys.stacked) {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge floor : 𝕋} {fuel : ℕ}
    {P : NonlinDASys.LoopPoint 𝕋 n p} {R : Zonotope (Vec 𝕋 n)}
    {rel : NonlinDASys.AlgRelation 𝕋 n p} {errX : Vec 𝕋 n} {errY : Vec 𝕋 p} : -- --- CONCL ---
    ∀ res ∈ NonlinDASys.linReachLoopFloat fm U options enlarge floor fuel P R rel errX errY,
      0 < toReal options.Δt ∧ ∀ {T : ℝ} {x : ℝ → Vec ℝ n} {y : ℝ → Vec ℝ p} {u : ℝ → Vec ℝ m}
        {z : ℝ → Vec ℝ sys.q}, 0 ≤ T → T ≤ toReal options.Δt →
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U.toSet x y u z →
        ContinuousOn y (Set.Icc 0 T) → rel.Holds (x 0) (y 0) →
        (∀ t ∈ Set.Icc 0 T, x t ∈ res.Rti.toSet ∧ res.rel.Holds (x t) (y t)) ∧
          (T = toReal options.Δt → x T ∈ res.Rtp.toSet) := by -- --- PROOF ---
  intro res hres
  simp only [NonlinDASys.linReachLoopFloat, Option.bind_eq_bind, Option.mem_def,
    Option.bind_eq_some_iff, Interval.materialise_eq] at hres
  obtain ⟨s, hs, hres⟩ := hres
  obtain ⟨hΔ, hout⟩ := aux_loop h _ _ res hres
  refine ⟨hΔ, fun {T x y u z} hT0 hTΔ traj hy hrel => hout hT0 hTΔ traj hy fun i => ?_⟩
  -- the deviation at the start is within `s`
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  have hx := Zonotope.interval_contains R traj.init
  have hw := aux_start (P := P) hx hrel
  unfold NonlinDASys.step_startBound at hs
  split_ifs at hs with hsmall
  · rw [Option.some.injEq] at hs
    subst hs
    exact aux_mag hw i
  · obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact aux_mag (h.algBoundFloat_mem hx hw (Zonotope.interval_contains U (traj.input 0 h0))
      (traj.constraint 0 h0) K hK) i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
