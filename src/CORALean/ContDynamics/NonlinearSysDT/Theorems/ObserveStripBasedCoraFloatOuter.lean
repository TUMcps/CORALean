module

public import CORALean.ContDynamics.NonlinearSysDT.Operations.ObserveStripBasedCoraFloat
public import CORALean.ContDynamics.NonlinearSysDT.Theorems.LinReachFloatOuter
public import CORALean.ContDynamics.LinearSysDT.Theorems.ObserveStripBasedCoraFloatOuter

@[expose] public section

/-!
# The nonlinear strip-based observers hold the true state

For a run `x(k+1) = f(x(k), u(k)) + w(k)` with `x(0)` in `X₀`, the disturbances in `W`, the inputs
in their sets and the noises in `V`, every estimate of
`NonlinearSysDT.observeStripBasedCoraFloat` holds the state of its time, by induction over the
steps: the step holds the next state (`linReachFloat_outer`), and so does its cut
(`observeStripBasedCoraFloat_outer` of the linear observer).

## Inputs
* `sys` – the state equation
* `fm` – float model
* `κ` – tensor order
* `oe` – order of the deviations
* `ρ` – order of the estimates
* `C` – output matrix
* `cut` – the cut of the steps
* `X₀` – initial zonotope
* `W` – disturbance zonotope
* `V` – noise zonotope
* `U` – input sets
* `y` – boxes of the measurements
* `x` – the true states
* `w` – the true disturbances
* `u` – the true inputs
* `v` – the true noises

## Hypotheses
* `h` – the model encloses the state equation
* `h0` – the start lies in `X₀`
* `hw` – the disturbances lie in `W`
* `hv` – the noises lie in `V`
* `hu` – the input of a step lies in its set
* `hx` – the states are a run of the system
* `hy` – the measurement of a step lies in its box

## Conclusion
* the state at step `k` lies in the estimate `k`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m p : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The estimates after the first hold the states after the first. -/
private theorem aux_run {sys : NonlinearSys n m} {fm : NonlinearSys.FloatThirdModel 𝕋 n m}
    (h : fm.Encloses sys) (κ oe ρ : ℕ)
    (cut : ℕ → Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 p) → Zonotope (Vec 𝕋 n))
    (W : Zonotope (Vec 𝕋 n)) (x w : ℕ → Vec ℝ n) (u : ℕ → Vec ℝ m)
    (z : ℕ → Vec ℝ p) (hw : ∀ k, w k ∈ W.toSet) (hx : ∀ k, x (k + 1) = sys.f (x k) (u k) + w k)
    (hcut : ∀ (j k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)), x j ∈ Z.toSet →
      z j ∈ Y.toSet → x j ∈ (cut k Z Y).toSet) : -- --- CONCL ---
    ∀ (uy : List (Zonotope (Vec 𝕋 m) × Interval (Vec 𝕋 p))) (j k : ℕ) (R : Zonotope (Vec 𝕋 n)),
      x j ∈ R.toSet →
      (∀ i U Y, uy[i]? = some (U, Y) → u (j + i) ∈ U.toSet ∧ z (j + i + 1) ∈ Y.toSet) →
      ∀ L, NonlinearSysDT.step_observeRunCoraFloat fm κ oe ρ cut W k R uy = some L →
        ∀ i R', L[i]? = some R' → x (j + i + 1) ∈ R'.toSet := by -- --- PROOF ---
  intro uy
  induction uy with
  | nil =>
    intro j k R _ _ L hL i R' hR'
    simp only [NonlinearSysDT.step_observeRunCoraFloat, Option.some.injEq] at hL
    subst hL
    simp at hR'
  | cons uy₀ rest ih =>
    obtain ⟨U, Y⟩ := uy₀
    intro j k R hR huy L hL i R' hR'
    obtain ⟨hu, hz⟩ := huy 0 U Y rfl
    simp only [NonlinearSysDT.step_observeRunCoraFloat, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Zonotope.materialise_eq] at hL
    obtain ⟨S, hS, L', hL', rfl⟩ := hL
    -- the step holds `f(x, u)`, and with the disturbance the next state
    have hstep := NonlinearSysDT.linReachFloat_outer h (Option.mem_def.mpr hS) hR hu
    have hpred : x (j + 1) ∈ (Zonotope.plus S.1 W).toSet := by
      rw [hx j]
      exact Zonotope.plus_outer _ _ ⟨_, hstep, _, hw j, rfl⟩
    -- its cut and reduction hold it too, and the rest of the run goes on from there
    have h1 := Zonotope.reduceGirard_outer _ ρ (hcut (j + 1) k _ Y hpred hz)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hR'
      subst hR'
      exact h1
    | succ i =>
      have h2 := ih (j + 1) (k + 1) _ h1 (fun i U Y hi => by
        have := huy (i + 1) U Y hi
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) L' hL' i R' (by simpa using hR')
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every estimate of the strip-based observer holds the state of its time. -/
theorem NonlinearSysDT.observeStripBasedCoraFloat_outer {sys : NonlinearSys n m}
    {fm : NonlinearSys.FloatThirdModel 𝕋 n m} (h : fm.Encloses sys) (κ oe ρ : ℕ) (C : Mat 𝕋 p n)
    (cut : LinearSysDT.ObserveStripCutCora 𝕋 n p) (X₀ W : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 p)) (U : List (Zonotope (Vec 𝕋 m))) (y : List (Interval (Vec 𝕋 p)))
    (x w : ℕ → Vec ℝ n) (u : ℕ → Vec ℝ m) (v : ℕ → Vec ℝ p) (h0 : x 0 ∈ X₀.toSet)
    (hw : ∀ k, w k ∈ W.toSet) (hv : ∀ k, v k ∈ V.toSet)
    (hu : ∀ k Uk, U[k]? = some Uk → u k ∈ Uk.toSet)
    (hx : ∀ k, x (k + 1) = sys.f (x k) (u k) + w k)
    (hy : ∀ k Y, y[k]? = some Y → toRealMat C *ᵥ x k + v k ∈ Y.toSet) : -- --- CONCL ---
    ∀ L ∈ NonlinearSysDT.observeStripBasedCoraFloat fm κ oe ρ C cut X₀ W V U y,
      ∀ k R, L[k]? = some R → x k ∈ R.toSet := by -- --- PROOF ---
  intro L hL k R hR
  replace hL := Option.mem_def.mp hL
  -- every cut holds the state whose measurement lies in the box: the linear observer's first
  have hcut : ∀ (j k : ℕ) (Z : Zonotope (Vec 𝕋 n)) (Y : Interval (Vec 𝕋 p)),
      x j ∈ Z.toSet → toRealMat C *ᵥ x j + v j ∈ Y.toSet →
      x j ∈ (NonlinearSysDT.step_observeCutCoraFloat C cut V k Z Y).toSet := by
    intro j k Z Y hZ hY
    unfold NonlinearSysDT.step_observeCutCoraFloat
    dsimp only
    -- the linear observer at one measurement, of a system that stays where it is
    refine LinearSysDT.observeStripBasedCoraFloat_outer (fun _ _ => FloatOps.zero) C _ Z
      (Zonotope.point fun _ => FloatOps.zero) V 0 [Y] [] (fun _ => x j) (fun _ => 0)
      (fun _ => v j) hZ (fun _ => ?_) (fun _ => hv j) (by simp) (fun i Y' hi => ?_) 0 _ rfl
    · rw [Zonotope.toSet_point]
      exact funext fun _ => toReal_zero.symm
    · cases i with
      | zero =>
        obtain rfl : Y = Y' := by simpa using hi
        exact hY
      | succ i => simp at hi
  -- the first estimate, then the run from it
  cases y with
  | nil =>
    -- no measurement, no estimate
    simp only [NonlinearSysDT.observeStripBasedCoraFloat, Option.some.injEq] at hL
    subst hL
    simp at hR
  | cons y₀ ys =>
    simp only [NonlinearSysDT.observeStripBasedCoraFloat, Option.map_eq_some_iff] at hL
    obtain ⟨L', hL', rfl⟩ := hL
    have h1 := hcut 0 0 X₀ y₀ h0 (hy 0 y₀ rfl)
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hR
      subst hR
      exact h1
    | succ k =>
      have h2 := aux_run h κ oe ρ _ W x w u (fun j => toRealMat C *ᵥ x j + v j) hw hx hcut
        (U.zip ys) 0 1 _ h1 (fun i Uk Y hi => ?_) L' hL' k R (by simpa using hR)
      · simpa using h2
      · obtain ⟨hU, hY⟩ := List.getElem?_zip_eq_some.mp hi
        rw [Nat.zero_add]
        exact ⟨hu i Uk hU, hy (i + 1) Y hY⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
