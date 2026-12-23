module

public import CORALean.ContDynamics.Reach.Theorems.PeriodsSpec
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.AugmentTreeEval
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ControlNetEncloseTracks
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachNonlinFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses

@[expose] public section

/-!
# The oracle's closed loop encloses the real runs

What `neurNetContrSys.reach` evaluates, with no hypothesis left on the model or on the network: the
model of the augmented trees encloses the augmented system (`dynModelFloat_encloses`,
`augmentTree_eval`), a box off the domain of an operation being refused, and the enclosure of the
controller tracks the controller (`ControlNet.enclose_tracks`). So every zero-order-hold run of the
plant under the network is in the sets `reachClosedLoopFloat` returns.

## Inputs
* `M` – plant input dimension
* `sys` – closed-loop system
* `p` – tuning of the elementary functions
* `f` – trees of the plant's components
* `N` – controller
* `U_ext` – external input zonotope
* `options` – reachability options of a step, its size replaced
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `step` – linear step
* `X₀` – initial zonotope

## Hypotheses
* `hf` – the plant's field is the trees' value
* `hdt` – the system's period is the given one

## Conclusion
* every run is in the set over each step in its window, and in the set at each step's end
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every zero-order-hold run on `[0, tFinal]` from `X₀` of the plant the trees denote under the
network's function is in the set of every step over its window and in the set at its end, the steps
of period `i` starting at `i dt`. -/
theorem NeurNetContrSys.reachTreesFloat_outer {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {options : LinearSys.ReachFloatOptions 𝕋} {dt tFinal : ℚ}
    (hdt : sys.dt = dt) {Δts last : List 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep}
    {X₀ : Zonotope (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ Ws ∈ NeurNetContrSys.reachTreesFloat p f N U_ext options dt tFinal Δts last enlarge fuel
      step X₀,
      ∃ Δtss ∈ Reach.periods dt tFinal Δts last, Ws.length = Δtss.length ∧
        (∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length),
          Ws[i].length = Δtss[i].length) ∧
        ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))}
          {x : ℝ → Vec ℝ n} {v : ℝ → Vec ℝ sys.nExt}
          {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
          sys.IsTrajectoryTo N.eval tFinal X₀ (toSet U_ext) W x v w →
          ∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length) (j : ℕ) (hj : j < Ws[i].length),
            (∀ t ∈ Set.Icc ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take j).sum)
                ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum),
                  x t ∈ toSet Ws[i][j].1) ∧
              x ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum) ∈
                toSet Ws[i][j].2 := by -- --- PROOF ---
  intro Ws hWs
  simp only [NeurNetContrSys.reachTreesFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hWs
  obtain ⟨Δtss, hps, hrun⟩ := hWs
  -- the sizes of the steps of a period sum to its length
  have hΔ : ∀ (i : ℕ) (hi : i < Δtss.length), (i : ℝ) * sys.dt < (tFinal : ℝ) ∧
      (Δtss[i].map toReal).sum = min sys.dt ((tFinal : ℝ) - (i : ℝ) * sys.dt) := fun i hi => by
    obtain ⟨h1, -, h2⟩ := (Reach.periods_spec Δtss hps).2.2 i hi
    have hs : (Δtss[i].map toReal).sum = (((Δtss[i].map ToRat.toRat).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map]
      simp [Function.comp_def, ToRat.toReal_toRat]
    rw [hs, h2, hdt]
    exact ⟨by exact_mod_cast h1, by push_cast; rfl⟩
  -- the model encloses the augmented plant, the network's enclosure tracks the controller
  exact ⟨Δtss, hps, sys.reachClosedLoopFloat_outer
    (NonlinearSys.dynModelFloat_encloses (sys.augmentTree_eval hf)) N.enclose_tracks hΔ Ws hrun⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
