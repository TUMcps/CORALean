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
meets every specification at every time of its window up to the horizon, `[0, tFinal]` whole. The
reach of each initial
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
* `options` – reachability options of a step, its size replaced
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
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
* `h` – the verdict is verified

## Conclusion
* every run meets every specification at every time of its window up to the horizon
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   23-December-2026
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
    (hdt : sys.dt = dt) {Δts last : List 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep}
    {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)} {cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ}
    {depth : ℕ} {X₀ : Zonotope (Vec 𝕋 n)} {c : σ}
    (h : (NeurNetContrSys.verifyTreesFloat p f N U_ext options dt tFinal Δts last enlarge fuel step
        specs cut depth X₀ c).verified
      = true) : -- --- CONCL ---
    ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))} {x : ℝ → Vec ℝ n}
      {v : ℝ → Vec ℝ sys.nExt} {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
      sys.IsTrajectoryTo N.eval tFinal X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) (tFinal : ℝ),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) →
          s.spec.Holds {x t} := by -- --- PROOF ---
  -- 1. what a verdict of one initial set gives for the runs that start in it
  let Safe : Vec ℝ n → Prop := fun y =>
    ∀ (W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))) (x : ℝ → Vec ℝ n)
      (v : ℝ → Vec ℝ sys.nExt) (w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)),
      x 0 = y → sys.IsTrajectoryTo N.eval tFinal X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) (tFinal : ℝ),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) → s.spec.Holds {x t}
  have hV : ∀ Z : Zonotope (Vec 𝕋 n),
      NeurNetContrSys.step_verdict p f N U_ext options dt tFinal Δts last enlarge fuel step specs Z
        = true → ∀ y ∈ Z.toSet, Safe y := by
    intro Z hZ y hy W x v w hxy traj s hs t ht hwin
    rw [NeurNetContrSys.step_verdict] at hZ
    split at hZ
    · exact absurd hZ (by simp)
    rename_i Ws hWs
    -- the run starts in this set as well
    have traj' : sys.IsTrajectoryTo N.eval tFinal Z (toSet U_ext) W x v w :=
      ⟨hxy ▸ hy, traj.flow⟩
    obtain ⟨Δtss, hps, hlen, hlens, henc⟩ := sys.reachTreesFloat_outer hf hdt Ws hWs
    rw [Option.mem_def.1 hps, Option.getD_some] at hZ
    -- the periods start at the multiples of `dt` and their steps span the horizon
    obtain ⟨-, htot, hspec⟩ := Reach.periods_spec Δtss hps
    have hstart : ∀ (i : ℕ), i < Δtss.length →
        ((((((Δtss.map (·.map ToRat.toRat)).take i).map List.sum).sum : ℚ)) : ℝ) = i * sys.dt :=
      fun i hi => by
        rw [← List.map_take, List.map_map, hdt]
        exact_mod_cast (hspec i hi).2.1
    have hsum : ∀ (l : List 𝕋) (j : ℕ), ((((l.map ToRat.toRat).take j).sum : ℚ) : ℝ)
        = ((l.map toReal).take j).sum := fun l j => by
      rw [Rat.cast_list_sum, List.map_take, List.map_map]
      simp [Function.comp_def, ToRat.toReal_toRat]
    have hW : Ws.map List.length = (Δtss.map (·.map ToRat.toRat)).map List.length := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      simpa using hlens i (by simpa using h1) (by simpa using h2)
    -- the check of these sets, at the times of the reach
    refine NeurNetContrSys.checkReachFloat_sound specs _ _ _ hZ hW x traj'.init ?_ s hs t ?_ hwin
    · intro i hi hi' j hj
      have hi'' : i < Δtss.length := by simpa using hi'
      have hr := henc traj' i hi hi'' j hj
      simp only [List.getElem_map]
      push_cast [hstart i hi'', hsum]
      exact hr
    · rw [List.map_map]
      have he : ((Δtss.map (List.sum ∘ (·.map ToRat.toRat))).sum : ℚ) = tFinal := htot
      rw [he]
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
