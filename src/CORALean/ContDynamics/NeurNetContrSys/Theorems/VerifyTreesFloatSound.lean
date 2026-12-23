module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.CheckReachFloatNeNil
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.CheckReachFloatSound
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachTreesFloatOuter
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.VerifySplitFloatSound
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopeIntervalContains

@[expose] public section

/-!
# `verified` means every run from the initial set meets the specifications

A `verified` of `verifyTreesFloat` holds for the real closed loop: every zero-order-hold
run of the plant the trees denote under the network's function, from a point of the initial set,
meets every specification at every time of its window up to the horizon. The reach of each initial
set is proven (`reachTreesFloat_outer`), the check of its sets sound
(`checkReachFloat_sound`), and the splits cover the box of the initial set
(`verifySplitFloat_sound`).

## Inputs
* `M` – plant input dimension
* `sys` – the closed-loop system
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – the controller
* `U_ext` – external input set
* `options` – reachability options of one step
* `dt` – control period
* `tFinal` – horizon
* `H` – number of periods
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `step` – linear step
* `specs` – the specifications
* `cut` – the dimension a box is cut at, and its next state
* `depth` – number of levels of the splits
* `X₀` – the initial set
* `c` – the state of `cut`

## Hypotheses
* `hf` – the plant's field is the trees' value
* `hdt` – the system's period is the given one
* `hdt0` – the period is positive
* `hH` – the horizon is `H` periods
* `h` – the verdict is verified

## Conclusion
* every run meets every specification at every time of its window up to the horizon
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ} {σ : Type}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.verifyTreesFloat_sound {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {options : LinearSys.ReachFloatOptions 𝕋} {dt tFinal : ℚ}
    (hdt : sys.dt = dt) (hdt0 : 0 < dt) {H : ℕ} (hH : H ∈ Reach.steps 0 tFinal dt)
    {enlarge : 𝕋} {fuel : ℕ} {step : NonlinearSys.LinearStep}
    {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)} {cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ}
    {depth : ℕ} {X₀ : Zonotope (Vec 𝕋 n)} {c : σ}
    (h : (NeurNetContrSys.verifyTreesFloat p f N U_ext options dt tFinal enlarge fuel step specs
        cut depth X₀ c).verified
      = true) : -- --- CONCL ---
    ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))} {x : ℝ → Vec ℝ n}
      {v : ℝ → Vec ℝ sys.nExt} {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
      sys.IsTrajectory N.eval H X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) (tFinal : ℝ),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) →
          s.spec.Holds {x t} := by -- --- PROOF ---
  -- 1. what a verdict of one initial set gives for the runs that start in it
  let Safe : Vec ℝ n → Prop := fun y =>
    ∀ (W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))) (x : ℝ → Vec ℝ n)
      (v : ℝ → Vec ℝ sys.nExt) (w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)),
      x 0 = y → sys.IsTrajectory N.eval H X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) (tFinal : ℝ),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) → s.spec.Holds {x t}
  have hV : ∀ Z : Zonotope (Vec 𝕋 n),
      NeurNetContrSys.step_verdict p f N U_ext options dt tFinal enlarge fuel step specs Z = true →
        ∀ y ∈ Z.toSet, Safe y := by
    intro Z hZ y hy W x v w hxy traj s hs t ht hwin
    rw [NeurNetContrSys.step_verdict] at hZ
    split at hZ
    · exact absurd hZ (by simp)
    rename_i Ws hWs
    -- the run starts in this set as well
    have traj' : sys.IsTrajectory N.eval H Z (toSet U_ext) W x v w :=
      ⟨hxy ▸ hy, traj.flow⟩
    obtain ⟨k, H', hk, hH', hlen, hW, henc⟩ := sys.reachTreesFloat_outer hf hdt Ws hWs
    -- the periods of the reach are those of the horizon
    have htot : (H : ℚ) * dt = tFinal := by
      simpa using (Reach.steps_spec _ hH).2
    have hHH : H' = H := by
      have h1 : (H' : ℝ) * sys.dt = (H : ℝ) * sys.dt := by
        rw [hH', ← htot, hdt]
        push_cast
        ring
      have h2 : sys.dt ≠ 0 := by
        rw [hdt]
        exact_mod_cast hdt0.ne'
      exact_mod_cast mul_right_cancel₀ h2 h1
    subst hHH
    -- a check without a step fails
    have hne := NeurNetContrSys.checkReachFloat_ne_nil _ _ _ _ hZ
    obtain ⟨W₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.head?_cons, Option.map_some, Option.getD_some, hW W₀ List.mem_cons_self] at hZ
    have hsum : ∀ j ≤ k, (((List.replicate k (ToRat.toRat options.Δt)).take j).sum : ℝ)
        = (j : ℝ) * toReal options.Δt := fun j hj => by
      rw [List.take_replicate, min_eq_left hj, List.sum_replicate, nsmul_eq_mul]
      simp [ToRat.toReal_toRat]
    have hper : (((List.replicate k (ToRat.toRat options.Δt)).sum : ℚ) : ℝ) = sys.dt := by
      have h' := hsum k le_rfl
      rwa [List.take_of_length_le (by simp), hk] at h'
    refine NeurNetContrSys.checkReachFloat_sound specs _ _ _ hZ
      (fun W' hW' => by simp [hW W' hW']) x traj'.init ?_ s hs t ?_ hwin
    · intro i hi j hj
      have hjk : j < k := hW _ (List.getElem_mem hi) ▸ hj
      have hr := henc traj' i hi j hj
      push_cast [hsum j hjk.le, hsum (j + 1) hjk, hper]
      exact_mod_cast hr
    · rw [hlen, Rat.cast_mul, hper, Rat.cast_natCast, hH']
      exact ht
  -- 2. the splits cover the box of the initial set
  intro W x v w traj s hs t ht hwin
  have hsafe : ∀ y ∈ X₀.interval.toSet, Safe y := by
    refine NeurNetContrSys.verifySplitFloat_sound _ _ cut depth _ _ c Safe
      (fun hw y _ W x v w hxy traj => ?_) (fun lo hi hl y hy => ?_) h
    · exact hV X₀ hw y (hxy ▸ traj.init) W x v w hxy traj
    · exact hV _ hl y (Interval.zonotope_contains _ hy)
  exact hsafe _ (X₀.interval_contains traj.init) W x v w rfl traj s hs t ht hwin

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
