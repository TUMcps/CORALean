module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.IsTrajectoryTo
public import CORALean.ContDynamics.NeurNetContrSys.Operations.Joint
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.AugmentNonlinFlow
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.JointMem
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.Restrict
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift
public import CORALean.NN.Layers.Definitions.Tracks
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceOuter

@[expose] public section

/-!
# `reachClosedLoopFloat` contains every sampled run, in every step

At a nonlinear plant, `reachWith_timePoint_outer`'s induction ([1, Alg. 2]) with CORA's loop in the
period: a period is a run of the augmented system (`augmentNonlin_flow`), started in the joint set
of the state set and the network's image. Each of its steps of `linReachLoopFloat` holds the run
over its window and at its end (`aux_period_outer`: the first step's end set holds the run at `Δt`,
re-anchored there it is a run of the next). The joint set holds `[x; π(x)]` for every state `x` of
the set (`joint_mem`) when the network's enclosure tracks `π`, i.e. keeps the generators of the
state set in front of the image (`Layer.Tracks`).

## Inputs
* `M` – plant input dimension
* `sys` – closed-loop system
* `fm` – float Hessian model of the augmented plant
* `L` – the network's layers, composed
* `π` – controller function
* `U_ext` – external input zonotope
* `options` – reachability options of a step, its size replaced
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `step` – linear step
* `T` – horizon
* `Δtss` – step sizes, a list per control period
* `X₀` – initial zonotope

## Hypotheses
* `hfm` – model encloses the augmented plant
* `hL` – the layers track the controller
* `hΔ` – every period starts before the horizon, its step sizes sum to its length

## Conclusion
* every run is in the set over each step in its window, and in the set at each step's end

## References

* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       13-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run of `sys` over the steps `Δts` from `R` under inputs in `U` is in each step's sets. -/
private theorem NonlinearSys.FloatHessModel.Encloses.aux_period_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {step : NonlinearSys.LinearStep} : -- --- CONCL ---
    ∀ (Δts : List 𝕋) {R : Zonotope (Vec 𝕋 n)} {err : Vec 𝕋 n}
      {W : List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))},
      fm.step_periodFloat U options enlarge fuel step Δts R err = some W →
        W.length = Δts.length ∧ 0 ≤ (Δts.map toReal).sum ∧
        ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
          sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (Δts.map toReal).sum) R.toSet
            U.toSet x u y → ∀ (j : ℕ) (hj : j < W.length),
              (∀ t ∈ Set.Icc ((Δts.map toReal).take j).sum ((Δts.map toReal).take (j + 1)).sum,
                x t ∈ W[j].1.toSet) ∧
              x ((Δts.map toReal).take (j + 1)).sum ∈ W[j].2.toSet := by -- --- PROOF ---
  intro Δts
  induction Δts with
  | nil =>
    intro R err W hW
    simp only [NonlinearSys.FloatHessModel.step_periodFloat, Option.some.injEq] at hW
    subst hW
    exact ⟨rfl, le_rfl, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons Δt Δts ih =>
    intro R err W hW
    simp only [NonlinearSys.FloatHessModel.step_periodFloat, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hW
    obtain ⟨⟨Rτ, Rt, err'⟩, hstep, rest, hrest, hpure⟩ := hW
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    obtain ⟨hΔt, hout⟩ := h.linReachLoopFloat_outer _ _ _ hstep
    obtain ⟨hlen, hnn, hind⟩ := ih hrest
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by simp [hlen], by positivity, fun {x u y} traj j hj => ?_⟩
    change 0 < toReal Δt at hΔt
    -- the first step, on its own window
    have hsub : Set.Icc 0 (toReal Δt) ⊆ Set.Icc 0 (toReal Δt + (Δts.map toReal).sum) :=
      fun s hs => ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨hwin, hend⟩ := hout (traj.restrict hsub)
    have hend' : x (toReal Δt) ∈ (Rt.reduce options.ρ).materialise.toSet := by
      rw [Zonotope.materialise_eq]
      exact Zonotope.reduce_outer Rt options.ρ hend
    cases j with
    | zero =>
      refine ⟨fun t ht => ?_, by simpa using hend'⟩
      have hx := Zonotope.reduce_outer Rτ options.ρ (hwin t (by simpa using ht))
      simpa [Zonotope.materialise_eq] using hx
    | succ j =>
      -- the run re-anchored at the end of the first step, from where that step left it
      have hmaps : Set.MapsTo (fun s => toReal Δt + s) (Set.Icc 0 (Δts.map toReal).sum)
          (Set.Icc 0 (toReal Δt + (Δts.map toReal).sum)) := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have shifted := traj.shift (R₀' := (Rt.reduce options.ρ).materialise.toSet) hmaps
        (hsub ⟨hΔt.le, le_rfl⟩) hend'
      obtain ⟨h1, h2⟩ := hind shifted j (by simpa using hj)
      simp only [List.take_succ_cons, List.sum_cons]
      refine ⟨fun t ht => ?_, h2⟩
      have := h1 (t - toReal Δt) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using this

omit [ToRat 𝕋] in
/-- A state is kept by the restriction of the augmented state to the plant's. -/
private theorem aux_plantStates_mem {Z : Zonotope (Vec 𝕋 (n + m))} {x : Vec ℝ n} {a : Vec ℝ m}
    (h : Fin.append x a ∈ Z.toSet) : x ∈ (step_plantStates Z).toSet := by
  rw [step_plantStates, Zonotope.materialise_eq]
  simpa only [Fin.append_left] using Zonotope.project_outer Z (Fin.castAdd m) ⟨_, h, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every zero-order-hold run on `[0, T]` from `X₀` is, wherever `reachClosedLoopFloat`
returns sets, in the set of every step over its window and in the set at its end, the network being
the composite of layers `L` that track `π`. -/
theorem NeurNetContrSys.reachClosedLoopFloat_outer {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n)
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + sys.m) sys.nExt} (hfm : fm.Encloses sys.augmentNonlin)
    {L : Layer 𝒵[𝕋] n sys.m} {π : Vec ℝ n → Vec ℝ sys.m} (hL : L.Tracks π)
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋}
    {fuel : ℕ} {step : NonlinearSys.LinearStep}
    {T : ℝ} {Δtss : List (List 𝕋)}
    (hΔ : ∀ (i : ℕ) (hi : i < Δtss.length), (i : ℝ) * sys.dt < T ∧
      (Δtss[i].map toReal).sum = min sys.dt (T - (i : ℝ) * sys.dt))
    {X₀ : Zonotope (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ Ws ∈ fm.reachClosedLoopFloat (NeurNetContrSys.joint L.enclose) U_ext options enlarge
      fuel step Δtss X₀,
      Ws.length = Δtss.length ∧
      (∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length), Ws[i].length = Δtss[i].length) ∧
      ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))}
        {x : ℝ → Vec ℝ n} {v : ℝ → Vec ℝ sys.nExt}
        {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
        sys.IsTrajectoryTo π T X₀ (toSet U_ext) W x v w →
        ∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length) (j : ℕ) (hj : j < Ws[i].length),
          (∀ t ∈ Set.Icc ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take j).sum)
              ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum),
              x t ∈ toSet Ws[i][j].1) ∧
            x ((i : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum) ∈
              toSet Ws[i][j].2 := by -- --- PROOF ---
  -- the periods from the `i₀`-th on, from any set that holds the state at its start
  suffices key : ∀ (Δtss : List (List 𝕋)) (i₀ : ℕ)
      (_ : ∀ (i : ℕ) (hi : i < Δtss.length), ((i₀ + i : ℕ) : ℝ) * sys.dt < T ∧
        (Δtss[i].map toReal).sum = min sys.dt (T - ((i₀ + i : ℕ) : ℝ) * sys.dt))
      (X : Zonotope (Vec 𝕋 n)), ∀ Ws ∈ fm.reachClosedLoopFloat
      (NeurNetContrSys.joint L.enclose) U_ext options enlarge fuel step Δtss X,
      Ws.length = Δtss.length ∧
      (∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length), Ws[i].length = Δtss[i].length) ∧
      ∀ {W : Set (Vec ℝ (ContDynamics.nrOfDisturbances sys.plant))}
        {x : ℝ → Vec ℝ n} {v : ℝ → Vec ℝ sys.nExt}
        {w : ℝ → Vec ℝ (ContDynamics.nrOfDisturbances sys.plant)},
        sys.IsTrajectoryTo π T X₀ (toSet U_ext) W x v w →
        (Δtss ≠ [] → x ((i₀ : ℝ) * sys.dt) ∈ toSet X) →
        ∀ (i : ℕ) (hi : i < Ws.length) (hi' : i < Δtss.length) (j : ℕ) (hj : j < Ws[i].length),
          (∀ t ∈ Set.Icc (((i₀ + i : ℕ) : ℝ) * sys.dt + ((Δtss[i].map toReal).take j).sum)
              (((i₀ + i : ℕ) : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum),
                x t ∈ toSet Ws[i][j].1) ∧
            x (((i₀ + i : ℕ) : ℝ) * sys.dt + ((Δtss[i].map toReal).take (j + 1)).sum) ∈
              toSet Ws[i][j].2 by
    -- the statement is that of the first period
    intro Ws hWs
    obtain ⟨h1, h2, h3⟩ := key Δtss 0 (by simpa using hΔ) X₀ Ws hWs
    refine ⟨h1, h2, fun {W x v w} traj i hi hi' j hj => ?_⟩
    simpa using h3 traj (fun _ => by simpa using traj.init) i hi hi' j hj
  -- induction on the periods left
  clear hΔ Δtss
  intro Δtss
  induction Δtss with
  | nil =>
    intro i₀ _ X Ws hWs
    simp only [NonlinearSys.FloatHessModel.reachClosedLoopFloat, Option.mem_def,
      Option.some.injEq] at hWs
    subst hWs
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons Δts Δtss ih =>
    intro i₀ hΔ X Ws hWs
    simp only [NonlinearSys.FloatHessModel.reachClosedLoopFloat, Option.mem_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hWs
    -- the joint set, the sets of the first period and those of the rest
    obtain ⟨J, hJ, Ŵ, hŴ, rest, hrest, hpure⟩ := hWs
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    obtain ⟨hlen, -, hstep⟩ := hfm.aux_period_outer Δts hŴ
    obtain ⟨hr1, hr2, hr3⟩ := ih (i₀ + 1) (fun i hi => by
      have h := hΔ (i + 1) (by simpa using hi)
      rw [show i₀ + (i + 1) = i₀ + 1 + i by omega] at h
      simpa only [List.getElem_cons_succ] using h) _ rest hrest
    obtain ⟨hT, hsum⟩ := hΔ 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at hT hsum
    refine ⟨by simp [hr1], fun i hi hi' => ?_, fun {W x v w} traj hX => ?_⟩
    · cases i with
      | zero => simp [hlen]
      | succ i => simpa using hr2 i (by simpa using hi) (by simpa using hi')
    -- the period is a run of the augmented system, started in the joint set
    obtain ⟨-, haug⟩ := sys.augmentNonlin_flow (traj.flow i₀ hT)
    have hstart := NeurNetContrSys.joint_mem hL X J hJ _ (hX (by simp))
    have run := haug (toSet J) (by simp only [add_zero]; exact hstart)
    have hsets := hstep (x := fun t => Fin.append (x ((i₀ : ℝ) * sys.dt + t))
      (π (x ((i₀ : ℝ) * sys.dt)))) (u := fun t => v ((i₀ : ℝ) * sys.dt + t))
      (y := fun _ i => i.elim0) (by rw [hsum]; exact run)
    -- the plant's sets of the period hold the state over the steps and at their ends
    have hper : ∀ (j : ℕ) (hj : j < Ŵ.length),
        (∀ t ∈ Set.Icc ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take j).sum)
          ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take (j + 1)).sum),
            x t ∈ toSet (step_plantStates Ŵ[j].1)) ∧
          x ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take (j + 1)).sum) ∈
            toSet (step_plantStates Ŵ[j].2) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hsets j hj
      refine ⟨fun t ht => ?_, aux_plantStates_mem h2⟩
      have := h1 (t - (i₀ : ℝ) * sys.dt) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx := aux_plantStates_mem this
      rwa [add_sub_cancel] at hx
    -- so the set at its end holds the state the next period starts from, if there is one
    have hend : Δtss ≠ [] → x (((i₀ + 1 : ℕ) : ℝ) * sys.dt) ∈ toSet (step_periodEnd X
        (Ŵ.map fun S => (step_plantStates S.1, step_plantStates S.2))) := by
      intro hne
      -- a period before another one is whole
      have hdt : sys.dt = (Δts.map toReal).sum := by
        have h := (hΔ 1 (by simpa using List.length_pos_iff.2 hne)).1
        push_cast at h
        rw [hsum, min_eq_left (by linarith)]
      rcases Nat.eq_zero_or_pos Δts.length with h0 | hN
      · have hnil : Ŵ = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
        have hdt0 : sys.dt = 0 := by rw [hdt, List.length_eq_zero_iff.mp h0]; simp
        simpa [step_periodEnd, hnil, hdt0] using hX (by simp)
      · have hj : Δts.length - 1 < Ŵ.length := by omega
        -- the end of the last step is the end of the period
        have hlast := (hper (Δts.length - 1) hj).2
        rw [Nat.sub_add_cancel hN, List.take_of_length_le (by simp), ← hdt] at hlast
        have htime : ((i₀ + 1 : ℕ) : ℝ) * sys.dt = (i₀ : ℝ) * sys.dt + sys.dt := by
          push_cast; ring
        rw [htime]
        have hget : Ŵ.getLast? = some Ŵ[Δts.length - 1] := by
          rw [List.getLast?_eq_getElem?, hlen]
          exact List.getElem?_eq_getElem hj
        simpa [step_periodEnd, List.getLast?_map, hget] using hlast
    -- the first period, or one of the rest
    intro i hi hi' j hj
    cases i with
    | zero => simpa using hper j (by simpa using hj)
    | succ i =>
      have h := hr3 traj hend i (by simpa using hi) (by simpa using hi') j (by simpa using hj)
      rw [show i₀ + (i + 1) = i₀ + 1 + i by omega]
      exact h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
