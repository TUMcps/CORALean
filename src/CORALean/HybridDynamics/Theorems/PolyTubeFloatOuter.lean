module

public import CORALean.ContDynamics.NonlinearSys.Definitions.IsFlow
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyAdaptivePassFloatOuterOfLe
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyLoopFloatOuterOfLe
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift
public import CORALean.ContSet.PolyZonotope.Float.Instances
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ReduceCoraOuter
public import CORALean.HybridDynamics.Operations.PolyTubeFloat
public import CORALean.HybridDynamics.Theorems.FlowTubeFloatOuter

@[expose] public section

/-!
# `NonlinearSys.FloatHessModel.polyTubeFloat` holds the flows of `ẋ = f(x, u)`

The windows are a tube of the flows (`IsFlowTube`). A flow of the length `T` that is in the set at
the start of a step is, from there on, a run over the part of the step before `T`, which
`linReachPolyLoopFloat_outer_of_le` and `linReachPolyAdaptivePassFloat_outer_of_le` place in the two
sets of the step; reducing them keeps it there.

## Inputs
* `fm` – float Hessian model
* `sys` – nonlinear system
* `U` – input set
* `options` – step size, orders
* `method` – how a step is made
* `enlarge` – enlargement of the error
* `rounds` – iteration bound of a step's error loop
* `order` – order of equal exponent columns
* `exit` – test after which the stay ends
* `inv` – invariant
* `H` – horizon
* `X₀` – start set
* `fuel` – number of steps at most

## Hypotheses
* `h` – the model encloses the system
* `hexit` – a set for which the test holds misses the invariant

## Conclusion
* the windows are a tube of the flows from the start set
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The set at the time `a` holds the flows that last until then. -/
private def aux_encloses (sys : NonlinearSys n m) (U : Set (Vec ℝ m)) (X₀ : Set (Vec ℝ n)) (a : ℝ)
    (r : PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n) : Prop :=
  ∀ T x, sys.IsFlow U T x → x 0 ∈ X₀ → a ≤ T → x a ∈ r.1.toSet

/-- A step holds every run from its start set that is no longer than it. -/
private theorem aux_step {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m}
    (h : fm.Encloses sys) {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋}
    {method : NonlinearSys.PolyStepMethod 𝕋} {enlarge : 𝕋} {rounds : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {r : PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n} {w}
    (hw : fm.step_polyTubeWindow U options method enlarge rounds order r = some w) {T : ℝ}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q} (hT : 0 ≤ T)
    (hTΔ : T ≤ toReal options.Δt)
    (traj : sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) r.1.toSet U.toSet x u
      y) : -- --- CONCL ---
    w.2.1 = w.1.2 ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ w.1.1.toSet) ∧
      (T = toReal options.Δt → x T ∈ w.1.2.toSet) := by -- --- PROOF ---
  unfold NonlinearSys.FloatHessModel.step_polyTubeWindow at hw
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hw
  -- the sets before the reduction, by either method
  have key : (∀ t ∈ Set.Icc 0 T, x t ∈ o.1.toSet) ∧
      (T = toReal options.Δt → x T ∈ o.2.1.toSet) := by
    cases method with
    | lin tensor3 => exact (h.linReachPolyLoopFloat_outer_of_le o.1 o.2.1 o.2.2 ho).2 hT hTΔ traj
    | poly redFactor p =>
      obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp ho
      exact (h.linReachPolyAdaptivePassFloat_outer_of_le P hP).2 hT hTΔ traj
  refine ⟨rfl, fun t ht => ?_, fun hTe => ?_⟩ <;>
    simp only [PolyZonotope.materialise_eq]
  · exact PolyZonotope.reduceCora_outer _ _ _ (key.1 t ht)
  · exact PolyZonotope.reduceCora_outer _ _ _ (key.2 hTe)

/-- A step from a set at `a` that holds the flows holds them on `[a, a + Δt]`. -/
private theorem aux_window {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m}
    (h : fm.Encloses sys) {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋}
    {method : NonlinearSys.PolyStepMethod 𝕋} {enlarge : 𝕋} {rounds : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {X₀ : Set (Vec ℝ n)} {a : ℝ} (ha : 0 ≤ a)
    {r : PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n} (hΔ : 0 < toReal options.Δt)
    (hr : aux_encloses sys U.toSet X₀ a r) {w}
    (hw : fm.step_polyTubeWindow U options method enlarge rounds order r =
      some w) : -- --- CONCL ---
    aux_encloses sys U.toSet X₀ (a + toReal options.Δt) w.2 ∧
    ∀ T x, sys.IsFlow U.toSet T x → x 0 ∈ X₀ →
      (∀ t ∈ Set.Icc a (a + toReal options.Δt), t ≤ T → x t ∈ w.1.1.toSet) ∧
        (a + toReal options.Δt ≤ T → x (a + toReal options.Δt) ∈ w.1.2.toSet) := by -- --- PROOF ---
  -- the flow on the part of the step before `T`
  have key : ∀ T x, sys.IsFlow U.toSet T x → x 0 ∈ X₀ → a ≤ T → w.2.1 = w.1.2 ∧
      (∀ t ∈ Set.Icc a (a + toReal options.Δt), t ≤ T → x t ∈ w.1.1.toSet) ∧
        (a + toReal options.Δt ≤ T → x (a + toReal options.Δt) ∈ w.1.2.toSet) := by
    intro T x hx h₀ haT
    have hstart := hr T x hx h₀ haT
    obtain ⟨u, y, traj⟩ := hx
    set T' := min (toReal options.Δt) (T - a) with hT'
    have hT0 : 0 ≤ T' := le_min hΔ.le (by linarith)
    have hTT : T' ≤ T - a := min_le_right _ _
    have traj' := traj.shift (T' := Set.Icc 0 T') (t₀ := a) (R₀' := r.1.toSet)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨ha, haT⟩ hstart
    obtain ⟨h0, h1, h2⟩ := aux_step h hw hT0 (min_le_left _ _) traj'
    -- back in the time of the flow
    refine ⟨h0, fun t ht htT => ?_, fun hT => ?_⟩
    · have := h1 (t - a) ⟨by linarith [ht.1], le_min (by linarith [ht.2]) (by linarith)⟩
      rwa [add_sub_cancel] at this
    · have he : T' = toReal options.Δt := min_eq_left (by linarith)
      have := h2 he
      rwa [he] at this
  refine ⟨fun T x hx h₀ hT => ?_, fun T x hx h₀ => ⟨fun t ht htT => ?_, fun hT => ?_⟩⟩
  · obtain ⟨h0, -, h2⟩ := key T x hx h₀ (by linarith)
    rw [h0]; exact h2 hT
  · exact (key T x hx h₀ (ht.1.trans htT)).2.1 t ht htT
  · exact (key T x hx h₀ (by linarith)).2.2 hT


-- =======================================  MAIN THEOREM  ======================================= --

/-- The windows are a tube of the flows of `ẋ = f(x, u)`, `u ∈ U`, from `X₀`, up to the horizon
`H`. -/
theorem NonlinearSys.FloatHessModel.Encloses.polyTubeFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋}
    {method : NonlinearSys.PolyStepMethod 𝕋} {enlarge : 𝕋} {rounds : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {exit : PolyZonotope (Vec 𝕋 n) → Bool}
    {inv : Set (Vec ℝ n)} (hexit : ∀ R, exit R = true → Disjoint R.toSet inv) {H : 𝕋}
    {X₀ : PolyZonotope (Vec 𝕋 n)} {fuel : ℕ} : -- --- CONCL ---
    ∀ ws ∈ fm.polyTubeFloat U options method enlarge rounds order exit H X₀ fuel,
      IsFlowTube (sys.IsFlow U.toSet) inv (toReal H) X₀.toSet ws := by -- --- PROOF ---
  intro ws hws
  rw [Option.mem_def, NonlinearSys.FloatHessModel.polyTubeFloat] at hws
  split_ifs at hws with hpos
  have hΔ : 0 < toReal options.Δt := by
    have := toReal_lt_of_ltStrict (by simpa using hpos : ltStrict zero options.Δt = true)
    rwa [toReal_zero] at this
  refine flowTubeFloat_outer (inv := inv) (aux_encloses sys U.toSet X₀.toSet) hΔ
    (fun a rs o rs' ha hrs ho => aux_window h ha hΔ hrs ho) ?_ hexit ?_ ws hws
  · -- a last step, whose length is checked
    intro a rs l o ha hrs ho
    split_ifs at ho with hl
    have hl' : 0 < toReal l := by
      have := toReal_lt_of_ltStrict (by simpa using hl : ltStrict zero l = true)
      rwa [toReal_zero] at this
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨hl', (aux_window (options := { options with Δt := l }) h ha hl' hrs hw).2⟩
  · -- the start set
    intro T x _ h₀ _
    exact h₀

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
