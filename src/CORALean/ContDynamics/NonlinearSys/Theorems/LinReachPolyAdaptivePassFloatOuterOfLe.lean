module

public import CORALean.ContDynamics.LinearSys.Theorems.CanonicalFloatInput
public import CORALean.ContDynamics.LinearSys.Theorems.PolyPointFloatOuter
public import CORALean.ContDynamics.LinearSys.Theorems.PolyWindowFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyAdaptivePassFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.AbstrErrPolyAdaptiveFloatMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.FloatModelEnclosesBaseMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.FloatModelEnclosesMemOfFixedPoint
public import CORALean.ContDynamics.NonlinearSys.Theorems.IsTrajectoryExtendLinearized
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinearizeSub
public import CORALean.ContDynamics.NonlinearSys.Theorems.PrecompStatErrorAdaptiveFloatFiber
public import CORALean.ContDynamics.NonlinearSys.Theorems.PrecompStatErrorAdaptiveFloatMemZdelta
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeFoldContains
public import CORALean.ContSet.PolyZonotope.Float.Theorems.DepPointMemFiberDepPart
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PlusFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.SubDepPointMemIndepZonotope
public import CORALean.ContSet.PolyZonotope.Float.Theorems.FiberMaterialise
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemFiberOfIndep
public import CORALean.ContSet.PolyZonotope.Float.Theorems.OfIndepOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.IsCompact
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Float.Theorems.RecenterSubMem

@[expose] public section

/-!
# One pass of CORA's poly-adaptive step holds every shorter run

The loop of `linReachPolyAdaptivePassFloat` stops at an `error_adm` whose box holds
`VerrorDyn ⊕ Vstat`, the remainder over `Rmax` (`abstrErrPolyAdaptiveFloat_mem`). So the field less
`A (x - x✱)` lies in the window's input on `x✱ + Rdelta + Rdiff`, and every run dominated by it
stays there (`polyWindowFloat_outer`): the fixed point, which `Encloses.mem_of_fixedPoint` turns
into confinement of every run of `sys` in `x✱ + Rdelta + Rdiff`, a compact set inside `Rmax`. The
run's differences are then in `Rdiff`, its static error, a constant of the run, is a point of
`Vstat` at the factors of its start point (`precompStatErrorAdaptiveFloat_fiber`), and
`polyPointFloat_outer` puts the run's end in the end set.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the admissible error
* `redFactor` – reduction factor
* `p` – square root precision
* `fuel` – iteration bound
* `R` – start polynomial zonotope
* `errorAdm` – initial admissible error

## Hypotheses
* `h` – model encloses system

## Conclusion
* a successful pass has a positive width and encloses every run no longer than it, and at its end
  one of its length
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `f(x, u) - A(x - x✱) - s` is in `f(z✱) ⊕ B(U - u✱) ⊕ L` once the remainder less `s` is in `L`.
-/
private theorem aux_ppass_input {fm : NonlinearSys.FloatModel 𝕋 n m} {sys : NonlinearSys n m}
    (h : fm.Encloses sys) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (xs : Vec 𝕋 n) {U : Zonotope (Vec 𝕋 m)}
    {L : Zonotope (Vec 𝕋 n)} {x : Vec ℝ n} {u : Vec ℝ m} {s : Vec ℝ n}
    (hDs : fm.dom (Interval.point xs) (Interval.point U.c) = true) (hu : u ∈ U.toSet)
    (hL : sys.f x u - (sys.f (toRealVec xs) (toRealVec U.c)
      + Scalar.toRealMat A *ᵥ (x - toRealVec xs) + Scalar.toRealMat B *ᵥ (u - toRealVec U.c)) - s
      ∈ L.toSet) : -- --- CONCL ---
    sys.f x u - Scalar.toRealMat A *ᵥ (x - toRealVec xs) - s ∈
      (((fm.f (Interval.point xs) (Interval.point U.c)).zonotope ⊞
        Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B (Recenter.recenter U)) ⊞
          L).toSet := by -- --- PROOF ---
  set us := toRealVec U.c
  -- the field at the linearization point and the input share
  have hf₀ : sys.f (toRealVec xs) us ∈ (fm.f (Interval.point xs) (Interval.point U.c)).toSet :=
    h.f_mem _ _ hDs _ (Interval.mem_point (α := Vec 𝕋 n) xs) _
      (Interval.mem_point (α := Vec 𝕋 m) U.c)
  have hBu : Scalar.toRealMat B *ᵥ (u - us) ∈
      toSet (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B (Recenter.recenter U)) :=
    Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B _
      (Set.mem_biUnion (Set.mem_singleton _)
        (Set.mem_image_of_mem _ (Zonotope.sub_center_mem_recenter hu)))
  -- the field less its linear part is those two plus the remainder less `s`
  have hsplit : sys.f x u - Scalar.toRealMat A *ᵥ (x - toRealVec xs) - s
      = (sys.f (toRealVec xs) us + Scalar.toRealMat B *ᵥ (u - us))
        + (sys.f x u - (sys.f (toRealVec xs) us + Scalar.toRealMat A *ᵥ (x - toRealVec xs)
          + Scalar.toRealMat B *ᵥ (u - us)) - s) := by abel
  rw [hsplit]
  exact Plus.plus_outer _ _ (Set.add_mem_add (Plus.plus_outer _ _ (Set.add_mem_add
    (Interval.zonotope_contains _ hf₀) hBu)) hL)

/-- A zonotope whose box is within `e` in magnitude lies in the zonotope of `[-e, e]`. -/
private theorem aux_ppass_box {V : Zonotope (Vec 𝕋 n)} {e : Vec 𝕋 n}
    (hle : ∀ i, le (V.interval.normMag i) (e i) = true) : -- --- CONCL ---
    V.toSet ⊆ (⟨-e, e⟩ : Interval (Vec 𝕋 n)).zonotope.toSet := by -- --- PROOF ---
  intro v hv
  refine Interval.zonotope_contains _ fun i => ?_
  obtain ⟨h1, h2⟩ := Zonotope.interval_contains V hv i
  have habs : |v i| ≤ toReal (V.interval.normMag i) := by
    rw [Interval.normMag, toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs h1 h2
  have he := le_trans habs (toReal_le_of_le (hle i))
  show toReal ((-e) i) ≤ v i ∧ v i ≤ toReal (e i)
  rw [show (-e) i = neg (e i) from rfl, toReal_neg]
  exact ⟨by linarith [neg_abs_le (v i)], le_trans (le_abs_self _) he⟩

/-- The generator-free zonotope at `v` holds `v`. -/
private theorem aux_ppass_mem_pt {k : ℕ} (v : Vec 𝕋 k) : -- --- CONCL ---
    toRealVec v ∈ (⟨0, v, fun j => j.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩ :
      Zonotope (Vec 𝕋 k)).toSet := by -- --- PROOF ---
  refine ⟨toRealVec v, Zonotope.mem_nominalSet_iff.mpr ⟨fun j => j.elim0, fun j => j.elim0,
    fun i => by simp [toRealVec]⟩, 0, fun i => ?_, add_zero _⟩
  show toReal (zero : 𝕋) ≤ (0 : Vec ℝ k) i ∧ (0 : Vec ℝ k) i ≤ toReal (zero : 𝕋)
  rw [toReal_zero]
  exact ⟨le_refl 0, le_refl 0⟩

/-- A point of a set lies in the fiber at some factor values, given by position. -/
private theorem aux_ppass_factors {R : PolyZonotope (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ R.toSet) : -- --- CONCL ---
    ∃ α : ℕ → ℝ, (∀ k, |α k| ≤ 1) ∧ x ∈ R.fiber fun k => α k := by -- --- PROOF ---
  obtain ⟨a, ha, hfib⟩ := (PolyZonotope.mem_toSet_iff_fiber R x).mp hx
  refine ⟨fun k => if hk : k < R.p then a ⟨k, hk⟩ else 0, fun k => ?_, ?_⟩
  · by_cases hk : k < R.p
    · simpa only [dif_pos hk] using ha _
    · simp [hk]
  · simpa using hfib

/-- What the abstraction-error loop returns: a window of the linear step at some `error_adm`, the
differences `Rdiff` of which give the region `VerrorDyn` is read over, and a box of `VerrorDyn`
and `Vstat` within `error_adm`. -/
private theorem aux_ppass_loop {fm : NonlinearSys.FloatHessModel 𝕋 n m} {A : Mat 𝕋 n n}
    {B : Mat 𝕋 n m} {xs : Vec 𝕋 n} {Vbase : Zonotope (Vec 𝕋 n)}
    {Rdelta Vstat : PolyZonotope (Vec 𝕋 n)} {Zdelta : Zonotope (Vec 𝕋 (n + m))}
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge redFactor : 𝕋}
    {p : ℕ} : -- --- CONCL ---
    ∀ (fuel c : ℕ) (perf : 𝕋) (e : Vec 𝕋 n) (res : Zonotope (Vec 𝕋 n) × Vec 𝕋 n),
      fm.step_abstrErrLoopPolyAdaptive A B xs Vbase Rdelta Vstat Zdelta U options enlarge
        redFactor p fuel c perf e = some res →
      ∃ (e' : Vec 𝕋 n) (Wd Rdiff : PolyZonotope (Vec 𝕋 n)),
        (LinearSys.canonicalFloat A : LinearSys 𝕋 n).polyWindowFloat options.Δt
          options.η redFactor p (Vbase ⊞ (⟨-e', e'⟩ : Interval (Vec 𝕋 n)).zonotope) Rdelta
            = some (Wd, Rdiff) ∧
        fm.domHull ((Rdelta.zonotopeFold.materialise ⊞ Rdiff.zonotopeFold.materialise) ⊞
          (⟨0, xs, fun j => j.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩ :
            Zonotope (Vec 𝕋 n))).materialise.interval xs U = true ∧
        res.1 = fm.abstrErrPolyAdaptiveFloat A B xs ((Rdelta.zonotopeFold.materialise ⊞
          Rdiff.zonotopeFold.materialise) ⊞ (⟨0, xs, fun j => j.elim0,
            ⟨fun _ => zero, fun _ => zero⟩⟩ : Zonotope (Vec 𝕋 n))).materialise Zdelta Rdiff U
              redFactor p ∧
        ∀ i, le ((res.1 ⊞ Vstat.zonotopeFold.materialise).interval.normMag i) (e' i)
          = true := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro c perf e res hres
    unfold NonlinearSys.FloatHessModel.step_abstrErrLoopPolyAdaptive at hres
    exact absurd hres (by simp)
  | succ fuel ih =>
    intro c perf e res hres
    unfold NonlinearSys.FloatHessModel.step_abstrErrLoopPolyAdaptive at hres
    simp only [Option.bind_eq_some_iff] at hres
    obtain ⟨W, hwin, hres⟩ := hres
    split_ifs at hres with hdom hconv hdiv
    · simp only [Option.some.injEq] at hres
      subst hres
      exact ⟨e, W.1, W.2, hwin, by simpa using hdom, rfl, hconv⟩
    · exact ih _ _ _ _ hres

/-- The window holds the states and the differences of a run on `[0, T]`, `T ≤ Δt`, its field in the
input: the run goes on for the linearized system. -/
private theorem aux_ppass_window {sys : NonlinearSys n m} {A : Mat 𝕋 n n} {xs : Vec 𝕋 n}
    {Δt ζ : 𝕋} {η p : ℕ} {V : Zonotope (Vec 𝕋 n)} {X₀ : PolyZonotope (Vec 𝕋 n)}
    {WD : PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n)} (hΔt : 0 < toReal Δt)
    (hwin : (LinearSys.canonicalFloat A : LinearSys 𝕋 n).polyWindowFloat Δt η ζ p V X₀ = some WD)
    {T : ℝ} (hT : 0 ≤ T) (hTΔ : T ≤ toReal Δt) {R : Set (Vec ℝ n)} {U : Set (Vec ℝ m)}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q}
    (traj : sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R U x u y)
    (h₀ : x 0 - toRealVec xs ∈ X₀.toSet)
    (hV : ∀ t ∈ Set.Icc 0 T,
      sys.f (x t) (u t) - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ V.toSet) : -- --- CONCL ---
    ∀ t ∈ Set.Icc 0 T, x t - toRealVec xs ∈ WD.1.toSet ∧
      x t - toRealVec xs - (x 0 - toRealVec xs) ∈ WD.2.toSet := by -- --- PROOF ---
  intro t ht
  obtain ⟨sys', x', w, y', traj', hin, hx⟩ :=
    traj.extend_linearized A xs (Zonotope.isCompact_toSet V).isBounded hT hTΔ hV
  have h0 := hx 0 ⟨le_rfl, hT⟩
  have ltraj := traj'.linearize_sub (lsys := (LinearSys.canonicalFloat A : LinearSys 𝕋 n))
    (xs := toRealVec xs) (X₀ := X₀.toSet) (V := V.toSet) measurableSet_Icc (h0 ▸ h₀) hin
  -- the longer run in the window, and it is the given one at `t`
  have h := LinearSys.IsCanonicalTrajectory.polyWindowFloat_outer hΔt ltraj subset_rfl
    ⟨ht.1, ht.2.trans hTΔ⟩ _ hwin
  simpa only [hx t ht, h0] using h


-- =======================================  MAIN THEOREM  ======================================= --

/-- A successful pass has a positive width, and every run of `sys` on `[0, T]`, `T ≤ Δt`, from
`R` under inputs in `U` is in `Rti`, and in `Rtp` at `T = Δt`. -/
theorem NonlinearSys.FloatHessModel.Encloses.linReachPolyAdaptivePassFloat_outer_of_le
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge redFactor : 𝕋} {p fuel : ℕ}
    {R : PolyZonotope (Vec 𝕋 n)} {errorAdm : Vec 𝕋 n} : -- --- CONCL ---
    ∀ P ∈ fm.linReachPolyAdaptivePassFloat U options enlarge redFactor p fuel R errorAdm,
      0 < toReal options.Δt ∧ ∀ {T : ℝ} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m}
      {y : ℝ → Vec ℝ sys.q}, 0 ≤ T → T ≤ toReal options.Δt →
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 T, x t ∈ P.Rti.toSet) ∧
          (T = toReal options.Δt → x T ∈ P.Rtp.toSet) := by -- --- PROOF ---
  intro P (hP : fm.linReachPolyAdaptivePassFloat U options enlarge redFactor p fuel R errorAdm =
    some P)
  have hlt : ltStrict (zero : 𝕋) options.Δt = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    simp [NonlinearSys.FloatHessModel.linReachPolyAdaptivePassFloat, hc] at hP
  have hΔt : 0 < toReal options.Δt := by
    have := toReal_lt_of_ltStrict hlt
    rwa [toReal_zero] at this
  -- unfold the pass, and name its parts
  unfold NonlinearSys.FloatHessModel.linReachPolyAdaptivePassFloat at hP
  simp only [hlt, if_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hP
  obtain ⟨_, -, E, hE, W, hW, Rtp, hRtp, hpure⟩ := hP
  simp only [pure, Option.some.injEq] at hpure
  subst hpure
  set Rc : Zonotope (Vec 𝕋 n) := ⟨0, R.c, fun j => j.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩
    with hRc
  set xs := (fm.toFloatModel.linPointFloat options.Δt Rc U).1 with hxs
  set A := (fm.toFloatModel.linearizeFloat xs U.c).1 with hA
  set B := (fm.toFloatModel.linearizeFloat xs U.c).2 with hB
  set Vbase := (fm.f (Interval.point xs) (Interval.point U.c)).zonotope ⊞
    Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B (Recenter.recenter U) with hVbase
  set Rdelta := R ⊞ (Interval.point (-xs)).zonotope.ofIndep with hRdelta
  set S := fm.precompStatErrorAdaptiveFloat xs U redFactor p Rdelta with hS
  refine ⟨hΔt, fun {T x u y} hT0 hTΔ traj => ?_⟩
  -- the loop's fixed point: the window at some `error_adm` whose box holds `VerrorDyn ⊕ Vstat`
  obtain ⟨e', Wd, Rdiff, hwin, hD, hV, hle⟩ := aux_ppass_loop _ _ _ _ E hE
  have hDs := ((Bool.and_eq_true _ _).mp hD).1
  set Vsz := S.1.zonotopeFold.materialise with hVsz
  set Verror := (⟨-e', e'⟩ : Interval (Vec 𝕋 n)).zonotope with hVerror
  set pt0 : Zonotope (Vec 𝕋 n) :=
    ⟨0, xs, fun j => j.elim0, ⟨fun _ => zero, fun _ => zero⟩⟩ with hpt0
  set Rmax := ((Rdelta.zonotopeFold.materialise ⊞ Rdiff.zonotopeFold.materialise) ⊞ pt0).materialise
    with hRmax
  -- the start set less `x✱`
  have hRd : ∀ x₀ ∈ R.toSet, x₀ - toRealVec xs ∈ Rdelta.toSet := by
    intro x₀ hx₀
    have hp := Zonotope.ofIndep_outer _ (Interval.zonotope_contains _
      (Interval.mem_point (α := Vec 𝕋 n) (-xs)))
    have hneg : RealImage.realImage (α := Vec 𝕋 n) (-xs) = -toRealVec xs := toRealVec_neg _
    rw [hneg] at hp
    have := Plus.plus_outer (S := PolyZonotope (Vec 𝕋 n)) R _ (Set.add_mem_add hx₀ hp)
    rwa [← sub_eq_add_neg] at this
  -- the region holds the start set and the differences
  have hK : ∀ {a d : Vec ℝ n}, a ∈ Rdelta.toSet → d ∈ Rdiff.toSet →
      toRealVec xs + a + d ∈ Rmax.toSet := by
    intro a d ha hd
    rw [hRmax, Zonotope.materialise_eq]
    have hm := Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ pt0 (Set.add_mem_add
      (Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) Rdelta.zonotopeFold.materialise
        Rdiff.zonotopeFold.materialise (Set.add_mem_add
          (by rw [Zonotope.materialise_eq]; exact PolyZonotope.zonotopeFold_contains _ ha)
          (by rw [Zonotope.materialise_eq]; exact PolyZonotope.zonotopeFold_contains _ hd)))
      (aux_ppass_mem_pt xs))
    rwa [show toRealVec xs + a + d = a + d + toRealVec xs by abel]
  -- the remainder less the static error is in `VerrorDyn`, the static error in `Vsz`
  have hrem : ∀ {x : Vec ℝ n} {v : Vec ℝ m} {a d : Vec ℝ n}, x - toRealVec xs = a + d →
      a ∈ Rdelta.toSet → d ∈ Rdiff.toSet → v ∈ U.toSet →
      sys.f x v - (sys.f (toRealVec xs) (toRealVec U.c) + Scalar.toRealMat A *ᵥ (x - toRealVec xs)
        + Scalar.toRealMat B *ᵥ (v - toRealVec U.c))
        - (fun i => Fin.append a (0 : Vec ℝ m) ⬝ᵥ (Scalar.toRealMat
          ((fm.hess (Interval.point xs) (Interval.point U.c) i).centerMat) *ᵥ
            Fin.append a (0 : Vec ℝ m)) / 2) ∈ E.1.toSet := by
    intro x v a d hxd ha hd hv
    -- the state is in the region
    have hx : x ∈ Rmax.toSet := by
      have := hK ha hd
      rwa [show toRealVec xs + a + d = x by rw [add_assoc, ← hxd]; abel] at this
    rw [hV]
    exact h.abstrErrPolyAdaptiveFloat_mem A B xs Rmax S.2 Rdiff U redFactor p hD hx hxd
      (fm.precompStatErrorAdaptiveFloat_mem_Zdelta xs U redFactor p Rdelta ha) hd hv
  -- the static error at a start point is in `Vstat`
  have hstat : ∀ {a : Vec ℝ n}, a ∈ Rdelta.toSet →
      (fun i => Fin.append a (0 : Vec ℝ m) ⬝ᵥ (Scalar.toRealMat
        ((fm.hess (Interval.point xs) (Interval.point U.c) i).centerMat) *ᵥ
          Fin.append a (0 : Vec ℝ m)) / 2) ∈ Vsz.toSet := by
    intro a ha
    rw [hVsz, Zonotope.materialise_eq]
    obtain ⟨α, hα, hfib⟩ := aux_ppass_factors ha
    obtain ⟨α', hα', -, hst⟩ := fm.precompStatErrorAdaptiveFloat_fiber xs U redFactor p Rdelta
      hα hfib
    exact PolyZonotope.zonotopeFold_contains _
      ((PolyZonotope.mem_toSet_iff_fiber _ _).mpr ⟨_, fun k => hα' k, hst⟩)
  -- on the region, the field less `A (x - x✱)` is in the loop's input
  have hloop : ∀ {x : Vec ℝ n} {v : Vec ℝ m} {a d : Vec ℝ n}, x - toRealVec xs = a + d →
      a ∈ Rdelta.toSet → d ∈ Rdiff.toSet → v ∈ U.toSet →
      sys.f x v - Scalar.toRealMat A *ᵥ (x - toRealVec xs) ∈ (Vbase ⊞ Verror).toSet := by
    intro x v a d hxd ha hd hv
    have hr := hrem hxd ha hd hv
    have hsum := Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) E.1 Vsz
      (Set.add_mem_add hr (hstat ha))
    rw [sub_add_cancel] at hsum
    have hL := aux_ppass_box hle hsum
    have hres := aux_ppass_input h.toEncloses A B xs hDs (s := 0) hv (L := Verror)
      (by rw [sub_zero]; exact hL)
    rwa [sub_zero] at hres
  -- every run dominated by the loop's input stays in `x✱ + Rdelta + Rdiff`
  set K : Set (Vec ℝ n) :=
    {y | ∃ a ∈ Rdelta.toSet, ∃ d ∈ Rdiff.toSet, y = toRealVec xs + a + d} with hKdef
  have hlinK : ∀ y ∈ K, ∀ v ∈ U.toSet, sys.f y v - Scalar.toRealMat A *ᵥ (y - toRealVec xs)
      ∈ (Vbase ⊞ Verror).toSet := by
    rintro y ⟨a, ha, d, hd, rfl⟩ v hv
    exact hloop (by abel) ha hd hv
  have hdom : ∀ (m' : ℕ) (sys' : NonlinearSys n m') (U' : Set (Vec ℝ m')) (x' : ℝ → Vec ℝ n)
      (u' : ℝ → Vec ℝ m') (y' : ℝ → Vec ℝ sys'.q),
      sys'.IsTrajectory (S := ExactSet) (Set.Icc 0 T) R.toSet U' x' u' y' →
      (∀ t ∈ Set.Icc 0 T, sys'.f (x' t) (u' t)
        - Scalar.toRealMat A *ᵥ (x' t - toRealVec xs) ∈ (Vbase ⊞ Verror).toSet) →
      ∀ t ∈ Set.Icc 0 T, x' t ∈ K := by
    intro m' sys' U' x' u' y' traj' hin t ht
    obtain ⟨-, hd⟩ := aux_ppass_window hΔt hwin hT0 hTΔ traj' (hRd _ traj'.init) hin t ht
    refine ⟨x' 0 - toRealVec xs, hRd _ traj'.init, _, hd, ?_⟩
    abel
  -- the set `K` is compact, so closed, and inside the zonotope `Rmax`
  have hKc : IsClosed K := by
    have : K = (fun p : Vec ℝ n × Vec ℝ n => toRealVec xs + p.1 + p.2) '' (Rdelta.toSet ×ˢ
        Rdiff.toSet) := by
      ext y
      simp only [hKdef, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨a, ha, d, hd, rfl⟩
        exact ⟨a, d, ⟨ha, hd⟩, rfl⟩
      · rintro ⟨a, d, ⟨ha, hd⟩, rfl⟩
        exact ⟨a, ha, d, hd, rfl⟩
    rw [this]
    exact ((PolyZonotope.isCompact_toSet Rdelta).prod (PolyZonotope.isCompact_toSet Rdiff)).image
      (by fun_prop) |>.isClosed
  have hKR : K ⊆ Rmax.toSet := by
    rintro _ ⟨a, ha, d, hd, rfl⟩
    exact hK ha hd
  -- the loop's input set is bounded and nonempty
  have hVb : Bornology.IsBounded (Vbase ⊞ Verror).toSet := (Zonotope.isCompact_toSet _).isBounded
  have hVne : (Vbase ⊞ Verror).toSet.Nonempty := by
    have h0 : (0 : Vec ℝ n) ∈ (⟨-e', e'⟩ : Interval (Vec 𝕋 n)).toSet := fun i => by
      have h1 := toReal_le_of_le (hle i)
      have h2 : 0 ≤ toReal ((E.1 ⊞ Vsz).interval.normMag i) := by
        rw [Interval.normMag, toReal_maximum, toReal_absolute]
        exact le_max_of_le_left (abs_nonneg _)
      show toReal ((-e') i) ≤ 0 ∧ 0 ≤ toReal (e' i)
      rw [show (-e') i = neg (e' i) from rfl, toReal_neg]
      constructor <;> linarith
    exact ⟨_, Plus.plus_outer Vbase _ (Set.add_mem_add
      (h.toEncloses.base_mem B xs hDs (traj.input 0 ⟨le_rfl, hT0⟩))
      (Interval.zonotope_contains _ h0))⟩
  -- the fixed point confines the run
  have hconf := h.toEncloses.mem_of_fixedPoint (sys := sys) hT0 (K := K)
    (Scalar.toRealMat A) hD hVb hVne hKc
    (hKR.trans (Zonotope.interval_contains Rmax)) hdom hlinK traj
  have hw : ∀ t ∈ Set.Icc 0 T, sys.f (x t) (u t)
      - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ (Vbase ⊞ Verror).toSet :=
    fun t ht => hlinK _ (hconf t ht) _ (traj.input t ht)
  -- the run's differences are in `Rdiff`, so its remainder less the static error is in `VerrorDyn`
  have hdiff : ∀ t ∈ Set.Icc 0 T,
      x t - toRealVec xs - (x 0 - toRealVec xs) ∈ Rdiff.toSet := fun t ht =>
    (aux_ppass_window hΔt hwin hT0 hTΔ traj (hRd _ traj.init) hw t ht).2
  -- the static error of the run's start point, a constant of the run
  set stat : Vec ℝ n := fun i => Fin.append (x 0 - toRealVec xs) (0 : Vec ℝ m) ⬝ᵥ
    (Scalar.toRealMat ((fm.hess (Interval.point xs) (Interval.point U.c) i).centerMat) *ᵥ
      Fin.append (x 0 - toRealVec xs) (0 : Vec ℝ m)) / 2 with hstatdef
  -- the remainder at the run, less the static error at its start point, is in `VerrorDyn`
  have hrem_t : ∀ t ∈ Set.Icc 0 T, sys.f (x t) (u t) - (sys.f (toRealVec xs)
      (toRealVec U.c) + Scalar.toRealMat A *ᵥ (x t - toRealVec xs)
        + Scalar.toRealMat B *ᵥ (u t - toRealVec U.c))
      - stat ∈ E.1.toSet :=
    fun t ht => hrem (by abel) (hRd _ traj.init) (hdiff t ht) (traj.input t ht)
  have hstat₀ : stat ∈ Vsz.toSet := hstat (hRd _ traj.init)
  -- the field less its static error is in the pass's input
  have hfield : ∀ t ∈ Set.Icc 0 T, sys.f (x t) (u t)
      - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) - stat ∈ (Vbase ⊞ E.1).toSet :=
    fun t ht => aux_ppass_input h.toEncloses A B xs hDs (traj.input t ht) (hrem_t t ht)
  -- the window
  have hwf : ∀ t ∈ Set.Icc 0 T, sys.f (x t) (u t)
      - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ ((Vbase ⊞ E.1) ⊞ Vsz).toSet := by
    intro t ht
    have := Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) _ Vsz
      (Set.add_mem_add (hfield t ht) hstat₀)
    rwa [sub_add_cancel] at this
  have hpt : toRealVec xs ∈ (Interval.point xs).zonotope.ofIndep.toSet :=
    Zonotope.ofIndep_outer _ (Interval.zonotope_contains _ (Interval.mem_point xs))
  have hback : ∀ {Z : PolyZonotope (Vec 𝕋 n)} {z : Vec ℝ n}, z - toRealVec xs ∈ Z.toSet →
      z ∈ (Z ⊞ (Interval.point xs).zonotope.ofIndep).toSet := fun {Z z} hz => by
    have := Plus.plus_outer (S := PolyZonotope (Vec 𝕋 n)) Z _ (Set.add_mem_add hz hpt)
    rwa [sub_add_cancel] at this
  refine ⟨fun t ht => ?_, fun hTe => ?_⟩
  · exact hback (aux_ppass_window hΔt hW hT0 hTΔ traj (hRd _ traj.init) hwf t ht).1
  · -- the end set: the start point's factors carry the static error
    subst hTe
    obtain ⟨α₀, hα₀, hfib0⟩ := aux_ppass_factors (hRd _ traj.init)
    obtain ⟨α, hαb, hαα, hstat_fib⟩ := fm.precompStatErrorAdaptiveFloat_fiber xs U redFactor p
      Rdelta hα₀ hfib0
    have hfib : x 0 - toRealVec xs ∈ Rdelta.fiber (fun k : Fin Rdelta.p => α k) := by
      rwa [show (fun k : Fin Rdelta.p => α k) = fun k : Fin Rdelta.p => α₀ k from
        funext fun k => hαα k k.isLt]
    set vd := S.1.nominal.point (fun k : Fin S.1.p => α k) with hvd
    -- the input less the constant `vd` is in the input of `polyPointFloat`
    set Vt := (Vbase ⊞ E.1) ⊞ S.1.indepZonotope with hVt
    set Uset : Set (Vec ℝ n) := (fun z => z + vd) '' Vt.toSet with hUset
    have hUb : Bornology.IsBounded Uset :=
      ((Zonotope.isCompact_toSet Vt).image (continuous_id.add continuous_const)).isBounded
    have hUV : ∀ z ∈ Uset, z - vd ∈ Vt.toSet := by
      rintro _ ⟨y, hy, rfl⟩
      simpa using hy
    -- the field less `A (x - x✱)` is in the shifted input
    have hin : ∀ t ∈ Set.Icc 0 (toReal options.Δt), sys.f (x t) (u t)
        - Scalar.toRealMat A *ᵥ (x t - toRealVec xs) ∈ Uset := by
      intro t ht
      refine ⟨_ - vd, ?_, sub_add_cancel _ _⟩
      have := Plus.plus_outer (S := Zonotope (Vec 𝕋 n)) (Vbase ⊞ E.1) S.1.indepZonotope
        (Set.add_mem_add (hfield t ht)
          (PolyZonotope.sub_depPoint_mem_indepZonotope S.1 hstat_fib))
      rwa [sub_add_sub_cancel] at this
    have lt3 := traj.linearize_sub (lsys := (LinearSys.canonicalFloat A : LinearSys 𝕋 n))
      (xs := toRealVec xs) (X₀ := Rdelta.toSet) (V := Uset)
      measurableSet_Icc (hRd _ traj.init) hin
    exact hback (LinearSys.IsCanonicalTrajectory.polyPointFloat_outer hΔt lt3 hαb hfib
      (PolyZonotope.depPoint_mem_fiber_depPart S.1 _) hUb hUV _ hRtp)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
