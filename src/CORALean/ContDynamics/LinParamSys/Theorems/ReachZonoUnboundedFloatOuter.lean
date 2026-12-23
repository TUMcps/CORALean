module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoUnboundedFloat
public import CORALean.ContDynamics.LinParamSys.Theorems.IsTrajectoryShift
public import CORALean.ContDynamics.LinParamSys.Theorems.ReachZonoVaryingFloatOuter
public import CORALean.ContDynamics.Reach.Theorems.StepsSpecToReal
public import CORALean.ContSet.Conversion.Float.Instances

@[expose] public section

/-!
# `reachZonoUnboundedFloat` holds every run at all times

A run stays in the windows of the first list up to the horizon. After every multiple of `K` steps it
is in the box: it is at the start, and `K` steps on by the test, as the rest of a run is a run
(`LinParamSys.IsTrajectory.shift`). A time after the horizon is in one of the last `K` windows of
the run from the box, counted from the last multiple that leaves the horizon behind.

## Inputs
* `sys` – linear parametric system
* `c` – offset of the system
* `params` – initial set, input set, initial and final time
* `options` – time step, Taylor order to start from, zonotope order
* `I` – box
* `K` – steps after which the sets from the box return to it

## Hypotheses
* `hc` – the float offset is the system's

## Conclusion
* the state at every time is in a set over a step of one of the two lists
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open ContSet ContSetLike SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.reachZonoUnboundedFloat_outer (sys : LinParamSys 𝕄𝒵[𝕋] n) {c : Vec 𝕋 n}
    (hc : Scalar.toRealVec c = sys.c)
    {params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ}
    {options : LinearSys.ReachFloatOptions 𝕋} {I : Interval (Vec 𝕋 n)} {K : ℕ} : -- --- CONCL ---
    ∀ Rs ∈ sys.reachZonoUnboundedFloat c params options I K,
      ∀ {A : ℝ → Mat ℝ n n} {B : ℝ → Mat ℝ n sys.m} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ sys.m},
        (∀ H : ℝ, sys.IsTrajectory (S := 𝒵[𝕋]) (Set.Icc 0 H) params.X₀ params.U x u A B) →
        ∀ t ≥ 0, ∃ R ∈ Rs.1 ++ Rs.2, x t ∈ R.Rti.toSet := by -- --- PROOF ---
  intro Rs hRs A B x u traj t ht
  simp only [LinParamSys.reachZonoUnboundedFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.guard_eq_some'] at hRs
  obtain ⟨first, h1, second, h2, -, ⟨hK, hX₀⟩, RK, hRK, -, hback, rfl⟩ := hRs
  obtain ⟨N₁, hN₁, hl₁, hrun₁⟩ := sys.reachZonoVaryingFloat_outer hc _ h1
  obtain ⟨N₂, hN₂, hl₂, hrun₂⟩ := sys.reachZonoVaryingFloat_outer hc _ h2
  set r := toReal options.Δt with hr
  have hr0 : 0 < r := by
    simp only [LinParamSys.reachZonoVaryingFloat, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h1
    obtain ⟨N, hN, -⟩ := h1
    exact (Reach.steps_spec_toReal N hN).1
  have hKN : N₂ = N₁ + K := by
    have h : (N₂ : ℝ) * r = (N₁ + K : ℕ) * r := by
      rw [hN₂]; push_cast; rw [add_mul, hN₁, ToRat.toReal_toRat]; ring
    exact_mod_cast mul_right_cancel₀ hr0.ne' h
  -- the rest of the run from a time at which it is in the box
  have hrest : ∀ a : ℝ, 0 ≤ a → x a ∈ I.toSet → sys.IsTrajectory (S := 𝒵[𝕋])
      (Set.Icc 0 (((params.tFinal + K * ToRat.toRat options.Δt : ℚ) : ℝ) - params.tStart))
      I.zonotope params.U (fun s => x (a + s)) (fun s => u (a + s)) (fun s => A (a + s))
      (fun s => B (a + s)) := fun a ha hx =>
    (traj _).shift (Zonotope.isCompact_toSet_mat _) (Zonotope.isCompact_toSet_mat _)
      (Zonotope.isCompact_toSet _) ha le_rfl (Interval.zonotope_contains I hx)
  -- the state is in the box after every multiple of `K` steps
  have hbox : ∀ m : ℕ, x (m * K * r) ∈ I.toSet := fun m => by
    induction m with
    | zero =>
      have := Contains.contains_sound _ _ hX₀ (traj 0).init
      rw [Nat.cast_zero, zero_mul, zero_mul]
      exact this
    | succ m ih =>
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hRK
      have h := (hrun₂ (hrest _ (by positivity) ih) (K - 1) hlt).1
      rw [hget] at h
      have h' := Contains.contains_sound _ _ hback h
      have he : (m : ℝ) * K * r + (((K - 1 : ℕ) : ℝ) + 1) * r = ((m + 1 : ℕ) : ℝ) * K * r := by
        rw [Nat.cast_sub hK]; push_cast; ring
      rwa [he] at h'
  -- the step of the time
  set j := ⌊t / r⌋₊ with hj
  have hj1 : (j : ℝ) * r ≤ t := (le_div_iff₀ hr0).mp (Nat.floor_le (by positivity))
  have hj2 : t ≤ ((j : ℝ) + 1) * r := ((div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one _)).le
  rcases lt_or_ge j first.length with hlt | hge
  · exact ⟨_, List.mem_append_left _ (List.getElem_mem hlt), (hrun₁ (traj _) j hlt).2 t ⟨hj1, hj2⟩⟩
  · -- counted from the last multiple of `K` steps that leaves the horizon behind
    set m := (j - N₁) / K with hm
    have hmod : m * K + (j - N₁) % K = j - N₁ := Nat.div_add_mod' _ _
    have hlt' := Nat.mod_lt (j - N₁) hK
    set q := (j - N₁) % K
    have hjq : j = m * K + (N₁ + q) := by omega
    have hidx : N₁ + q < second.length := by omega
    have h := (hrun₂ (hrest (m * K * r) (by positivity) (hbox m)) (N₁ + q) hidx).2
      (t - m * K * r) ⟨?_, ?_⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨q, ?_, ?_⟩), by simpa using h⟩
      · rw [List.length_drop]; omega
      · rw [List.getElem_drop]; simp [hl₁]
    all_goals
      rw [hjq] at hj1 hj2
      push_cast at hj1 hj2 ⊢
      linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
