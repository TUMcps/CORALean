module

public import CORALean.ContDynamics.NeurNetContrSys.Theorems.FalsifyTreesFloatSound

@[expose] public section

/-!
# The violating run starts in the initial box, under an input of the input set

`falsifyTreesFloat_sound` speaks of the run from `x₀` under `u`. With `x₀` in the initial box
`[lo, hi]` and `u` in the input set `[uLo, uHi]`, both compared as numbers, this run is a run of
the loop as specified.

## Inputs
* `M` – number of plant inputs
* `sys` – closed loop
* `p` – depth of the elementary functions
* `f` – trees of the plant
* `N` – network
* `x₀` – start state
* `lo` – lower corner of the initial box
* `hi` – upper corner of the initial box
* `u` – external input, held
* `uLo` – lower corner of the input set
* `uHi` – upper corner of the input set
* `options` – options of the reach
* `dt` – control period
* `tFinal` – horizon
* `Δts` – step sizes of a period
* `last` – step sizes of the rest
* `enlarge` – growth of the guess of the linearization error
* `fuel` – bound on the error iteration
* `step` – algorithm of the linear step
* `specs` – specifications

## Hypotheses
* `hf` – the trees denote the plant
* `hx` – the start state lies in the initial box
* `hu` – the input lies in the input set
* `hdt` – `dt` is the loop's control period

## Conclusion
* at every time the certificate returns, a run from the initial box under an input of the input
  set exists that violates a specification
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSetLike Set

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.falsifyTreesFloat_sound_box {M : ℕ}
    (sys : NeurNetContrSys (NonlinearSys n M) 𝒵[𝕋] n) {p : ℕ} {f : Fin n → DynExpr 𝕋}
    (hf : ∀ x u, sys.plant.f x u = fun i => (f i).eval x u) {N : ControlNet 𝕋 n sys.m}
    {x₀ lo hi : Vec 𝕋 n} {u uLo uHi : Vec 𝕋 sys.nExt}
    (hx : ∀ i, ToRat.toRat (lo i) ≤ (ToRat.toRat (x₀ i) : ℚ) ∧
      ToRat.toRat (x₀ i) ≤ (ToRat.toRat (hi i) : ℚ))
    (hu : ∀ i, ToRat.toRat (uLo i) ≤ (ToRat.toRat (u i) : ℚ) ∧
      ToRat.toRat (u i) ≤ (ToRat.toRat (uHi i) : ℚ))
    {options : LinearSys.ReachFloatOptions 𝕋} {dt tFinal : ℚ} (hdt : sys.dt = dt)
    {Δts last : List 𝕋} {enlarge : 𝕋} {fuel : ℕ} {step : NonlinearSys.LinearStep}
    {specs : List (NeurNetContrSys.VerifySpec 𝕋 n)} : -- --- CONCL ---
    ∀ t ∈ NeurNetContrSys.falsifyTreesFloat p f N x₀ u options dt tFinal Δts last enlarge fuel step
      specs,
    0 < t ∧ t ≤ tFinal ∧ ∃ x : ℝ → Vec ℝ n,
      x 0 ∈ Icc (fun i => toReal (lo i)) (fun i => toReal (hi i)) ∧
      (fun i => toReal (u i)) ∈ Icc (fun i => toReal (uLo i)) (fun i => toReal (uHi i)) ∧
      sys.IsTrajectoryTo N.eval t (Interval.point x₀).zonotope {fun i => toReal (u i)} univ x
        (fun _ i => toReal (u i)) (fun _ i => i.elim0) ∧
      ∃ s ∈ specs, (∀ a b, s.window = some (a, b) → (t : ℝ) ∈ Icc (a : ℝ) b) ∧
        ¬ s.spec.Holds {x t} := by -- --- PROOF ---
  intro t ht
  obtain ⟨h0, hle, x, hx0, hrun, hviol⟩ :=
    NeurNetContrSys.falsifyTreesFloat_sound sys hf hdt t ht
  have hcast : ∀ a b : 𝕋, ToRat.toRat a ≤ (ToRat.toRat b : ℚ) → toReal a ≤ toReal b := by
    intro a b h
    rw [← ToRat.toReal_toRat a, ← ToRat.toReal_toRat b]
    exact_mod_cast h
  refine ⟨h0, hle, x, ?_, ?_, hrun, hviol⟩
  · rw [hx0]
    exact ⟨fun i => hcast _ _ (hx i).1, fun i => hcast _ _ (hx i).2⟩
  · exact ⟨fun i => hcast _ _ (hu i).1, fun i => hcast _ _ (hu i).2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
