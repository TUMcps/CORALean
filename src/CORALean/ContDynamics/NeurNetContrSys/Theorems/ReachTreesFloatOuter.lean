module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachTreesFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.AugmentTreeEval
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ControlNetEncloseTracks
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.ReachNonlinFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContDynamics.Reach.Theorems.StepsSpecToReal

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
* `options` – reachability options of one step
* `dt` – control period
* `tFinal` – horizon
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
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every zero-order-hold run, from `X₀` over `H = tFinal / dt` periods of `k = dt / Δt` steps, of
the plant the trees denote under the network's function is in the set of every step over its
window and in the set at its end. -/
theorem NeurNetContrSys.reachTreesFloat_outer {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {options : LinearSys.ReachFloatOptions 𝕋} {dt tFinal : ℚ}
    (hdt : sys.dt = dt) {enlarge : 𝕋} {fuel : ℕ} {step : NonlinearSys.LinearStep}
    {X₀ : Zonotope (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ Ws ∈ NeurNetContrSys.reachTreesFloat p f N U_ext options dt tFinal enlarge fuel step X₀,
      ∃ k H : ℕ, (k : ℝ) * toReal options.Δt = sys.dt ∧ (H : ℝ) * sys.dt = tFinal ∧
        Ws.length = H ∧ (∀ W ∈ Ws, W.length = k) ∧
        ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))}
          {x : ℝ → Vec ℝ n} {v : ℝ → Vec ℝ sys.nExt}
          {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
          sys.IsTrajectory N.eval H X₀ (toSet U_ext) W x v w →
          ∀ (i : ℕ) (hi : i < Ws.length) (j : ℕ) (hj : j < Ws[i].length),
            (∀ t ∈ Set.Icc ((i : ℝ) * sys.dt + (j : ℝ) * toReal options.Δt)
                ((i : ℝ) * sys.dt + ((j : ℝ) + 1) * toReal options.Δt), x t ∈ toSet Ws[i][j].1) ∧
              x ((i : ℝ) * sys.dt + ((j : ℝ) + 1) * toReal options.Δt) ∈
                toSet Ws[i][j].2 := by -- --- PROOF ---
  intro Ws hWs
  simp only [NeurNetContrSys.reachTreesFloat, Option.mem_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hWs
  obtain ⟨k, hk, H, hH, hrun⟩ := hWs
  -- the period and the horizon as numbers of steps
  obtain ⟨-, hkt⟩ := Reach.steps_spec_toReal k hk
  obtain ⟨-, hHt⟩ := Reach.steps_spec H hH
  have hper : (k : ℝ) * toReal options.Δt = sys.dt := by rw [hkt, hdt]; simp
  have hhor : (H : ℝ) * sys.dt = tFinal := by
    rw [hdt]
    have := congrArg (fun q : ℚ => (q : ℝ)) hHt
    simpa using this
  -- the model encloses the augmented plant, the network's enclosure tracks the controller
  exact ⟨k, H, hper, hhor, sys.reachClosedLoopFloat_outer
    (NonlinearSys.dynModelFloat_encloses (sys.augmentTree_eval hf)) N.enclose_tracks hper.symm
    Ws hrun⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
