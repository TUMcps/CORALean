module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.IsTrajectoryTo
public import CORALean.ContDynamics.NeurNetContrSys.Operations.ReachNonlinPolyFloat
public import CORALean.ContDynamics.NeurNetContrSys.Theorems.AugmentNonlinFlow
public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyFloatOuter
public import CORALean.ContDynamics.NonlinearSys.Theorems.Restrict
public import CORALean.ContDynamics.NonlinearSys.Theorems.Shift
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ConstructOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.NonzeroIndepGensOuter
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ProjectOuter

@[expose] public section

/-!
# `reachClosedLoopPolyFloat` contains every sampled run, in every step

`reachClosedLoopFloat_outer` on polynomial zonotopes, by the same induction ([1, Alg. 2]): a period
is a run of the augmented system (`augmentNonlin_flow`) from the joint set of the state set and the
network's image. Each step of `linReachPolyFloat` holds the run over its window and at its end
(`aux_periodPoly_outer`: the first step's end set holds the run, which from there is a run of the
next). Step `j` starts at the sum of the step sizes before it. The normal form of the projected sets
only drops zeros and adds equal monomials.

## Inputs
* `M` – plant input dimension
* `sys` – closed-loop system
* `fm` – float Hessian model of the augmented plant
* `jt` – joint enclosure of a state and the network's output
* `π` – controller function
* `U_ext` – external input zonotope
* `η` – Taylor order
* `ρ` – zonotope order
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `order` – the order of equal exponent columns
* `tensor3` – the orders of the error at tensor order 3, if any
* `T` – horizon
* `Δtss` – step sizes, a list per control period
* `X₀` – initial polynomial zonotope

## Hypotheses
* `hfm` – model encloses the augmented plant
* `hjt` – the joint set holds every state stacked with the controller's output
* `hΔ` – every period starts before the horizon, its step sizes sum to its length

## Conclusion
* every run is in the set over each step in its window, and in the set at each step's end

## References
* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic ContSetLike
open scoped CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A run of `sys` over the steps `Δts` from `R` under inputs in `U` is in each step's sets. -/
private theorem NonlinearSys.FloatHessModel.Encloses.aux_periodPoly_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {η ρ : ℕ} {enlarge : 𝕋} {fuel : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {tensor3 : Option (ℕ × ℕ)} : -- --- CONCL ---
    ∀ (Δts : List 𝕋) {R : PolyZonotope (Vec 𝕋 n)} {err : Vec 𝕋 n}
      {W : List (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n))},
      fm.step_periodPolyFloat U η ρ enlarge fuel order tensor3 Δts R err = some W →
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
    simp only [NonlinearSys.FloatHessModel.step_periodPolyFloat, Option.some.injEq] at hW
    subst hW
    exact ⟨rfl, le_rfl, fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons Δt Δts ih =>
    intro R err W hW
    simp only [NonlinearSys.FloatHessModel.step_periodPolyFloat, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hW
    obtain ⟨⟨S, Rτ, Rt⟩, hstep, rest, hrest, hpure⟩ := hW
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    obtain ⟨hΔt, hout⟩ := h.linReachPolyFloat_outer _ _ _ hstep
    obtain ⟨hlen, hnn, hind⟩ := ih hrest
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by simp [hlen], by positivity, fun {x u y} traj j hj => ?_⟩
    change 0 < toReal Δt at hΔt
    -- the first step, on its own window
    have hsub : Set.Icc 0 (toReal Δt) ⊆ Set.Icc 0 (toReal Δt + (Δts.map toReal).sum) :=
      fun s hs => ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨hwin, hend⟩ := hout (traj.restrict hsub)
    have hend' : x (toReal Δt) ∈ Rt.1.materialise.toSet := by
      rw [PolyZonotope.materialise_eq]
      exact hend
    cases j with
    | zero =>
      refine ⟨fun t ht => ?_, by simpa using hend'⟩
      have hx := hwin t (by simpa using ht)
      simpa [PolyZonotope.materialise_eq] using hx
    | succ j =>
      -- the run re-anchored at the end of the first step, from where that step left it
      have hmaps : Set.MapsTo (fun s => toReal Δt + s) (Set.Icc 0 (Δts.map toReal).sum)
          (Set.Icc 0 (toReal Δt + (Δts.map toReal).sum)) := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have shifted := traj.shift (R₀' := Rt.1.materialise.toSet) hmaps
        (hsub ⟨hΔt.le, le_rfl⟩) hend'
      obtain ⟨h1, h2⟩ := hind shifted j (by simpa using hj)
      simp only [List.take_succ_cons, List.sum_cons]
      refine ⟨fun t ht => ?_, h2⟩
      have := h1 (t - toReal Δt) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using this

omit [ToRat 𝕋] in
/-- A state is kept by the restriction of the augmented state to the plant's. -/
private theorem aux_plantStatesPoly_mem {order : ℕ → Array (Array ℕ) → Array ℕ}
    {P : PolyZonotope (Vec 𝕋 (n + m))} {x : Vec ℝ n} {a : Vec ℝ m}
    (h : Fin.append x a ∈ P.toSet) : x ∈ (step_plantStatesPoly order P).toSet := by
  rw [step_plantStatesPoly, PolyZonotope.materialise_eq]
  refine PolyZonotope.nonzeroIndepGens_outer _ (PolyZonotope.construct_outer _ order ?_)
  simpa only [Fin.append_left] using PolyZonotope.project_outer P (Fin.castAdd m) ⟨_, h, rfl⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every zero-order-hold run on `[0, T]` from `X₀` is, wherever
`reachClosedLoopPolyFloat` returns sets, in the set of every step over its window and in the set at
its end, for a joint set that holds `[x; π(x)]`. -/
theorem NeurNetContrSys.reachClosedLoopPolyFloat_outer {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒫𝒵[𝕋] n)
    {fm : NonlinearSys.FloatHessModel 𝕋 (n + sys.m) sys.nExt} (hfm : fm.Encloses sys.augmentNonlin)
    {jt : PolyZonotope (Vec 𝕋 n) → Option (PolyZonotope (Vec 𝕋 (n + sys.m)))}
    {π : Vec ℝ n → Vec ℝ sys.m}
    (hjt : ∀ X, ∀ J ∈ jt X, ∀ x ∈ X.toSet, (Fin.append x (π x) : Vec ℝ (n + sys.m)) ∈ J.toSet)
    {U_ext : Zonotope (Vec 𝕋 sys.nExt)} {η ρ : ℕ} {enlarge : 𝕋} {fuel : ℕ}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {tensor3 : Option (ℕ × ℕ)}
    {T : ℝ} {Δtss : List (List 𝕋)}
    (hΔ : ∀ (i : ℕ) (hi : i < Δtss.length), (i : ℝ) * sys.dt < T ∧
      (Δtss[i].map toReal).sum = min sys.dt (T - (i : ℝ) * sys.dt))
    {X₀ : PolyZonotope (Vec 𝕋 n)} : -- --- CONCL ---
    ∀ Ws ∈ fm.reachClosedLoopPolyFloat jt U_ext η ρ enlarge fuel order tensor3 Δtss X₀,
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
      (X : PolyZonotope (Vec 𝕋 n)), ∀ Ws ∈ fm.reachClosedLoopPolyFloat
      jt U_ext η ρ enlarge fuel order tensor3 Δtss X,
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
    simp only [NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat, Option.mem_def,
      Option.some.injEq] at hWs
    subst hWs
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons Δts Δtss ih =>
    intro i₀ hΔ X Ws hWs
    simp only [NonlinearSys.FloatHessModel.reachClosedLoopPolyFloat, Option.mem_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hWs
    -- the joint set, the sets of the first period and those of the rest
    obtain ⟨J, hJ, Ŵ, hŴ, rest, hrest, hpure⟩ := hWs
    simp only [pure, Option.some.injEq] at hpure
    subst hpure
    obtain ⟨hlen, -, hstep⟩ := hfm.aux_periodPoly_outer Δts hŴ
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
    have hstart := hjt X J hJ _ (hX (by simp))
    have run := haug (toSet J) (by simp only [add_zero]; exact hstart)
    have hsets := hstep (x := fun t => Fin.append (x ((i₀ : ℝ) * sys.dt + t))
      (π (x ((i₀ : ℝ) * sys.dt)))) (u := fun t => v ((i₀ : ℝ) * sys.dt + t))
      (y := fun _ i => i.elim0) (by rw [hsum]; exact run)
    -- the plant's sets of the period hold the state over the steps and at their ends
    have hper : ∀ (j : ℕ) (hj : j < Ŵ.length),
        (∀ t ∈ Set.Icc ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take j).sum)
          ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take (j + 1)).sum),
            x t ∈ toSet (step_plantStatesPoly order Ŵ[j].1)) ∧
          x ((i₀ : ℝ) * sys.dt + ((Δts.map toReal).take (j + 1)).sum) ∈
            toSet (step_plantStatesPoly order Ŵ[j].2) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hsets j hj
      refine ⟨fun t ht => ?_, aux_plantStatesPoly_mem h2⟩
      have := h1 (t - (i₀ : ℝ) * sys.dt) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx := aux_plantStatesPoly_mem (order := order) this
      rwa [add_sub_cancel] at hx
    -- so the set at its end holds the state the next period starts from, if there is one
    have hend : Δtss ≠ [] → x (((i₀ + 1 : ℕ) : ℝ) * sys.dt) ∈ toSet (step_periodEndPoly X
        (Ŵ.map fun S => (step_plantStatesPoly order S.1, step_plantStatesPoly order S.2))) := by
      intro hne
      -- a period before another one is whole
      have hdt : sys.dt = (Δts.map toReal).sum := by
        have h := (hΔ 1 (by simpa using List.length_pos_iff.2 hne)).1
        push_cast at h
        rw [hsum, min_eq_left (by linarith)]
      rcases Nat.eq_zero_or_pos Δts.length with h0 | hN
      · have hnil : Ŵ = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
        have hdt0 : sys.dt = 0 := by rw [hdt, List.length_eq_zero_iff.mp h0]; simp
        simpa [step_periodEndPoly, hnil, hdt0] using hX (by simp)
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
        simpa [step_periodEndPoly, List.getLast?_map, hget] using hlast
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
