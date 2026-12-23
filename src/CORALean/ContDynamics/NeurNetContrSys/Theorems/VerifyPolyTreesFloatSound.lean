module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.VerifyPolyTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.CheckReachFloatSound
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachPolyTreesFloatOuter
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.VerifySplitFloatSound
public import CORALean.ContSet.Conversion.Float.Theorems.IntervalZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeIntervalContains
public import CORALean.ContSet.Conversion.Float.Theorems.PolyZonotopeZonotopeContains
public import CORALean.ContSet.Conversion.Float.Theorems.ZonotopePolyZonotopeContains

@[expose] public section

/-!
# `verified` means every run from the initial set meets the specifications

A `verified` of `verifyPolyTreesFloat` holds for the real closed loop: every zero-order-hold
run of the plant the trees denote under the network's function, from a point of the initial set,
meets every specification at every time of its window up to the horizon. The reach of each initial
set is proven (`reachPolyTreesFloat_outer`), the check of its sets sound
(`checkReachFloat_sound`), and the splits cover the box of the initial set
(`verifySplitFloat_sound`).

## Inputs
* `M` – plant input dimension
* `sys` – the closed-loop system
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – the controller
* `U_ext` – external input set
* `Δts` – step sizes of one period
* `η` – Taylor order
* `ρ` – zonotope order
* `H` – number of periods
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `order` – column order of the polynomial zonotopes
* `tensor3` – orders of the third-order error, if used
* `specs` – the specifications
* `cut` – the dimension a box is cut at, and its next state
* `depth` – number of levels of the splits
* `X₀` – the initial set
* `c` – the state of `cut`

## Hypotheses
* `hf` – the plant's field is the trees' value
* `hdt` – the system's period is the sum of the steps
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

theorem NeurNetContrSys.verifyPolyTreesFloat_sound {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒫𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {Δts : List 𝕋} (hdt : sys.dt = (Δts.map toReal).sum)
    {η ρ H : ℕ} {enlarge : 𝕋} {fuel : ℕ} {order : ℕ → Array (Array ℕ) → Array ℕ}
    {tensor3 : Option (ℕ × ℕ)}
    {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)} {cut : σ → Vec 𝕋 n → Vec 𝕋 n → ℕ × σ}
    {depth : ℕ} {X₀ : PolyZonotope (Vec 𝕋 n)} {c : σ}
    (h : (NeurNetContrSys.verifyPolyTreesFloat p f N U_ext Δts η ρ H enlarge fuel order tensor3
        specs cut depth X₀ c).verified
      = true) : -- --- CONCL ---
    ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))} {x : ℝ → Vec ℝ n}
      {v : ℝ → Vec ℝ sys.nExt} {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
      sys.IsTrajectory N.eval H X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) ((H : ℝ) * sys.dt),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) →
          s.spec.Holds {x t} := by -- --- PROOF ---
  -- 1. what a verdict of one initial set gives for the runs that start in it
  let Safe : Vec ℝ n → Prop := fun y =>
    ∀ (W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))) (x : ℝ → Vec ℝ n)
      (v : ℝ → Vec ℝ sys.nExt) (w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)),
      x 0 = y → sys.IsTrajectory N.eval H X₀ (toSet U_ext) W x v w →
      ∀ s ∈ specs, ∀ t ∈ Set.Icc (0 : ℝ) ((H : ℝ) * sys.dt),
        (∀ a b, s.window = some (a, b) → t ∈ Set.Icc (a : ℝ) b) → s.spec.Holds {x t}
  have hV : ∀ Z : PolyZonotope (Vec 𝕋 n),
      NeurNetContrSys.step_verdictPoly p f N U_ext Δts η ρ H enlarge fuel order tensor3 specs Z
        = true → ∀ y ∈ Z.toSet, Safe y := by
    intro Z hZ y hy W x v w hxy traj s hs t ht hwin
    rw [NeurNetContrSys.step_verdictPoly] at hZ
    split at hZ
    · exact absurd hZ (by simp)
    rename_i Ws hWs
    -- the run starts in this set as well
    have traj' : sys.IsTrajectory N.eval H Z (toSet U_ext) W x v w :=
      ⟨hxy ▸ hy, traj.flow⟩
    obtain ⟨hH, hk, henc⟩ := sys.reachPolyTreesFloat_outer hf hdt Ws hWs
    -- the steps of a period add up to it
    have hδ : (Δts.map ToRat.toRat).map (fun q : ℚ => (q : ℝ)) = Δts.map toReal := by
      simp [Function.comp_def, ToRat.toReal_toRat]
    have hsum : ∀ j, ((((Δts.map ToRat.toRat).take j).sum : ℚ) : ℝ)
        = ((Δts.map toReal).take j).sum := fun j => by
      rw [Rat.cast_list_sum, List.map_take, hδ]
    have htot : (((Δts.map ToRat.toRat).sum : ℚ) : ℝ) = sys.dt := by
      rw [Rat.cast_list_sum, hδ, hdt]
    -- the check of these sets, at the times of the reach
    refine NeurNetContrSys.checkReachFloat_sound specs _ _ _ hZ ?_ x
      (Z.zonotope_contains traj'.init) ?_ s hs t ?_ hwin
    · intro W' hW'
      obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.1 hW'
      simp [hk W₀ hW₀]
    · intro i hi j hj
      have hi' : i < Ws.length := by simpa using hi
      have hj' : j < Ws[i].length := by simpa using hj
      have hr := henc traj' i hi' j hj'
      simp only [List.getElem_map]
      push_cast [hsum, htot]
      exact ⟨fun τ hτ => Ws[i][j].1.zonotope_contains (hr.1 τ hτ), Ws[i][j].2.zonotope_contains
          hr.2⟩
    · rw [List.length_map, hH, Rat.cast_mul, htot, Rat.cast_natCast]
      exact ht
  -- 2. the splits cover the box of the initial set
  intro W x v w traj s hs t ht hwin
  have hsafe : ∀ y ∈ X₀.interval.toSet, Safe y := by
    refine NeurNetContrSys.verifySplitFloat_sound _ _ cut depth _ _ c Safe
      (fun hw y _ W x v w hxy traj => ?_) (fun lo hi hl y hy => ?_) h
    · exact hV X₀ hw y (hxy ▸ traj.init) W x v w hxy traj
    · exact hV _ hl y (Zonotope.polyZonotope_contains _ (Interval.zonotope_contains _ hy))
  exact hsafe _ (X₀.interval_contains traj.init) W x v w rfl traj s hs t ht hwin

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
