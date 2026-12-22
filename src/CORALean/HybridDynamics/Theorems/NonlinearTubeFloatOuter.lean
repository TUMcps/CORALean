module

public import CORALean.ContDynamics.NonlinearSys.Definitions.IsFlow
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuterOfLe
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift
public import CORALean.ContSet.ZonoBundle.Float.Instances
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.HybridDynamics.Operations.NonlinearTubeFloat
public import CORALean.HybridDynamics.Theorems.FlowTubeFloatOuter

@[expose] public section

/-!
# `NonlinearSys.FloatHessModel.tubeFloat` holds the flows of `ẋ = f(x, u)`

The windows are a tube of the flows (`IsFlowTube`). A flow of the length `T` that is in a member's
set at the start of a step is, from there on, a run over the part of the step before `T`, which
`Encloses.linReachLoopFloat_outer_of_le` places in the two sets of the step; reducing them keeps it
there. So the flow is in every member of every window, whether it ends within a step or not.

## Inputs
* `fm` – float Hessian model
* `sys` – nonlinear system
* `U` – input set
* `options` – step size, orders
* `enlarge` – enlargement of the error
* `rounds` – iteration bound of a step's error loop
* `exit` – test after which the stay ends
* `inv` – invariant
* `H` – horizon
* `X₀` – start bundle
* `fuel` – number of steps at most

## Hypotheses
* `h` – the model encloses the system
* `hexit` – a set for which the test holds misses the invariant

## Conclusion
* the windows are a tube of the flows from the start bundle
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every answer of a successful `mapM` in `Option` comes from an entry. -/
private theorem aux_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], l', h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hc⟩
    · obtain ⟨a', ha', h'⟩ := aux_mapM hbs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- Every member's set at the time `a` holds the flows that last until then. -/
private def aux_encloses (sys : NonlinearSys n m) (U : Set (Vec ℝ m)) (X₀ : Set (Vec ℝ n)) (a : ℝ)
    (rs : List (Zonotope (Vec 𝕋 n) × Vec 𝕋 n)) : Prop :=
  ∀ T x, sys.IsFlow U T x → x 0 ∈ X₀ → a ≤ T → ∀ r ∈ rs, x a ∈ r.1.toSet

/-- A step from sets at `a` that hold the flows holds them on `[a, a + Δt]`. -/
private theorem aux_window {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m}
    (h : fm.Encloses sys) {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋}
    {enlarge : 𝕋} {rounds : ℕ} {X₀ : Set (Vec ℝ n)} {a : ℝ} (ha : 0 ≤ a)
    {rs : List (Zonotope (Vec 𝕋 n) × Vec 𝕋 n)} (hΔ : 0 < toReal options.Δt)
    (hrs : aux_encloses sys U.toSet X₀ a rs) {w}
    (hw : fm.step_tubeWindow U options enlarge rounds rs = some w) : -- --- CONCL ---
    aux_encloses sys U.toSet X₀ (a + toReal options.Δt) w.2 ∧
    ∀ T x, sys.IsFlow U.toSet T x → x 0 ∈ X₀ →
      (∀ t ∈ Set.Icc a (a + toReal options.Δt), t ≤ T → x t ∈ w.1.1.toSet) ∧
        (a + toReal options.Δt ≤ T → x (a + toReal options.Δt) ∈ w.1.2.toSet) := by -- --- PROOF ---
  unfold NonlinearSys.FloatHessModel.step_tubeWindow at hw
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hw
  -- the flow on the part of the step before `T`, in the two sets of every member
  have key : ∀ T x, sys.IsFlow U.toSet T x → x 0 ∈ X₀ → a ≤ T → ∀ o ∈ out,
      (∀ t ∈ Set.Icc a (a + toReal options.Δt), t ≤ T → x t ∈ o.1.toSet) ∧
        (a + toReal options.Δt ≤ T → x (a + toReal options.Δt) ∈ o.2.1.toSet) := by
    intro T x hx h₀ haT o ho
    obtain ⟨r, hr, hro⟩ := aux_mapM hout o ho
    obtain ⟨⟨Rτ, Rt, err⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp hro
    have hstart := hrs T x hx h₀ haT r hr
    obtain ⟨u, y, traj⟩ := hx
    set T' := min (toReal options.Δt) (T - a) with hT'
    have hT0 : 0 ≤ T' := le_min hΔ.le (by linarith)
    have hTT : T' ≤ T - a := min_le_right _ _
    have traj' := traj.shift (T' := Set.Icc 0 T') (t₀ := a) (R₀' := r.1.toSet)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨ha, haT⟩ hstart
    obtain ⟨h1, h2⟩ := (h.linReachLoopFloat_outer_of_le _ _ _ hstep).2 hT0 (min_le_left _ _) traj'
    simp only [Zonotope.materialise_eq]
    -- reducing the sets keeps the flow in them
    refine ⟨fun t ht htT => Reduce.reduce_outer Rτ _ ?_, fun hT => Reduce.reduce_outer Rt _ ?_⟩
    · have := h1 (t - a) ⟨by linarith [ht.1], le_min (by linarith [ht.2]) (by linarith)⟩
      rwa [add_sub_cancel] at this
    · have he : T' = toReal options.Δt := min_eq_left (by linarith)
      have := h2 he
      rwa [he] at this
  refine ⟨fun T x hx h₀ hT r hr => ?_, fun T x hx h₀ => ⟨fun t ht htT => ?_, fun hT => ?_⟩⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
    exact (key T x hx h₀ (by linarith) o ho).2 hT
  · refine (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hZ
    exact (key T x hx h₀ (ht.1.trans htT) o ho).1 t ht htT
  · refine (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hZ
    exact (key T x hx h₀ (by linarith) o ho).2 hT


-- =======================================  MAIN THEOREM  ======================================= --

/-- The windows are a tube of the flows of `ẋ = f(x, u)`, `u ∈ U`, from the bundle `X₀`, up to the
horizon `H`. -/
theorem NonlinearSys.FloatHessModel.Encloses.tubeFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {rounds : ℕ}
    {exit : ZonoBundle (Vec 𝕋 n) → Bool} {inv : Set (Vec ℝ n)}
    (hexit : ∀ R, exit R = true → Disjoint R.toSet inv) {H : 𝕋} {X₀ : ZonoBundle (Vec 𝕋 n)}
    {fuel : ℕ} : -- --- CONCL ---
    ∀ ws ∈ fm.tubeFloat U options enlarge rounds exit H X₀ fuel,
      IsFlowTube (sys.IsFlow U.toSet) inv (toReal H) X₀.toSet ws := by -- --- PROOF ---
  intro ws hws
  rw [Option.mem_def, NonlinearSys.FloatHessModel.tubeFloat] at hws
  split_ifs at hws with hpos
  have hΔ : 0 < toReal options.Δt := by
    have := toReal_lt_of_ltStrict (by simpa using hpos : ltStrict zero options.Δt = true)
    rwa [toReal_zero] at this
  refine flowTubeFloat_outer (inv := inv) (aux_encloses sys U.toSet X₀.toSet) hΔ
    (fun a rs o rs' ha hrs ho => aux_window h ha hΔ hrs ho) ?_ hexit ?_ ws hws
  · -- a last step, whose length the linear step checks
    intro a rs l o ha hrs ho
    split_ifs at ho with hl
    have hl' : 0 < toReal l := by
      have := toReal_lt_of_ltStrict (by simpa using hl : ltStrict zero l = true)
      rwa [toReal_zero] at this
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨hl', (aux_window (options := { options with Δt := l }) h ha hl' hrs hw).2⟩
  · -- the start sets
    intro T x hx h₀ _ r hr
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ
    exact SetIntersection.mem_toSet_ofFn.mp h₀ i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
