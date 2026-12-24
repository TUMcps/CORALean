module

public import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveSoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopePassFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ReachAdaptiveSoundFloatTable
public import CORALean.ContDynamics.LinearSys.Theorems.ReachAdaptiveSoundFloatTrial

@[expose] public section

/-!
# The sound adaptive reach is the verification pass on the grid it chooses

`LinearSys.verifyZonotopePassFloat` run on the steps of `LinearSys.reachAdaptiveSoundFloat` (their
sizes, their budgets, in full where they have sets) returns the same sets over the steps, float by
float, with the flags of any specifications. So a verification that chooses its grid with the
adaptive reach has already made the pass: it checks its specifications on the sets it has, and
`LinearSys.verifyZonotopePassFloat_sound` holds for the flags.

## Inputs
* `A` – float system matrix
* `c` – float center of the initial set
* `G` – float generators of the initial set
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set
* `C` – float output matrix
* `cert` – Lyapunov certificate `(P, L, a, σ)` of `A`, if any
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `T` – horizon
* `emax` – bound on the error of every set
* `N` – finest level
* `skip` – stretches of cells where no set is needed
* `fuel` – largest number of trials
* `specs` – float specifications

## Hypotheses
* none

## Conclusion
* the pass on the steps' grid returns their sets with the flags
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m k p q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The enclosures of a full step size are those of `Δt`, and without `[F]` and `[G]` those
of a propagated step. -/
private theorem LinearSys.aux_level {A : Mat 𝕋 n n} {s : Vec 𝕋 n} {u₀ : Interval (Mat 𝕋 n 1)}
    {MU : Interval (Mat 𝕋 n p)} {speed : Bool} {Δt : 𝕋}
    {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : LinearSys.verifyZonoLevelFloat A s u₀ MU Δt true speed = some L) : -- --- CONCL ---
    L.Δt = Δt ∧ LinearSys.verifyZonoLevelFloat A s u₀ MU Δt false speed
      = some { L with F := Interval.point fun _ _ => zero, speed := none } := by -- --- PROOF ---
  unfold LinearSys.verifyZonoLevelFloat at hL ⊢
  by_cases hpos : (!ltStrict zero Δt) = true
  · rw [if_pos hpos] at hL; simp at hL
  rw [if_neg hpos] at hL ⊢
  split at hL
  · simp at hL
  split at hL
  · simp at hL
  split at hL
  · simp at hL
  split_ifs at hL
  · rw [← Option.some.inj hL]
    exact ⟨rfl, by simp⟩
  split at hL
  · simp at hL
  rw [← Option.some.inj hL]
  exact ⟨rfl, by simp⟩

/-- A step at the level computed in full is the grid's step, whether or not it is in full. -/
private theorem LinearSys.aux_gridStep {A : Mat 𝕋 n n} {s : Vec 𝕋 n} {u₀ : Interval (Mat 𝕋 n 1)}
    {MU : Interval (Mat 𝕋 n p)} {C : Mat 𝕋 q n} (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    {cert : Option (Krylov.LyapunovCertificateFloat 𝕋)} {st : LinearSys.VerifyZonoState 𝕋 n m}
    {speed full : Bool} {Δt budget : 𝕋} {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    (hL : LinearSys.verifyZonoLevelFloat A s u₀ MU Δt true speed = some L)
    {r : LinearSys.VerifyZonoStep 𝕋 n m q}
    (hr : LinearSys.verifyZonoStepFloat s C cert full budget L st = some r) : -- --- CONCL ---
    r.sets.isSome = full ∧
    LinearSys.step_verifyZonoGridStepFloat A s u₀ MU C specs cert speed st ⟨Δt, full, budget⟩
      = some (r.sets.map fun S => (S.2.1, specs.map (LinearSys.verifySpecHoldsFloat S.2.1)),
        r.state) := by -- --- PROOF ---
  have hfull : r.sets.isSome = full := by
    unfold LinearSys.verifyZonoStepFloat at hr
    dsimp only at hr
    split at hr
    · simp at hr
    cases full <;> simp at hr <;> subst hr <;> rfl
  refine ⟨hfull, ?_⟩
  -- the level with or without `[F]` and `[G]`, which a propagated step does not read
  have hlev : ∃ F S, LinearSys.verifyZonoLevelFloat A s u₀ MU Δt full speed
        = some { L with F := F, speed := S } ∧
      LinearSys.verifyZonoStepFloat s C cert full budget { L with F := F, speed := S } st
        = some r := by
    cases full
    · exact ⟨_, _, (LinearSys.aux_level hL).2, by rw [← hr]; rfl⟩
    · exact ⟨L.F, L.speed, hL, hr⟩
  obtain ⟨F, S, h1, h2⟩ := hlev
  unfold LinearSys.step_verifyZonoGridStepFloat LinearSys.verifyZonoLevelAnyFloat
  simp only [h1, h2]

/-- The trials, as the pass on the grid of the steps they add. -/
private theorem LinearSys.aux_trials_eq {A : Mat 𝕋 n n} {s : Vec 𝕋 n} {u₀ : Interval (Mat 𝕋 n 1)}
    {MU : Interval (Mat 𝕋 n p)} {C : Mat 𝕋 q n} (specs : List (LinearSys.VerifySpecSet 𝕋 q))
    {cert : Option (Krylov.LyapunovCertificateFloat 𝕋)} {speed : Bool} {emax red bmax T : 𝕋} {N : ℕ}
    {skip : List (ℕ × ℕ)} {level : ℕ → Option (LinearSys.VerifyZonoLevel 𝕋 n p)}
    (hlev : ∀ i L, level i = some L →
      LinearSys.verifyZonoLevelFloat A s u₀ MU (halfPow i T) true speed = some L) : -- --- CONCL ---
    ∀ (fuel j i : ℕ) (share : 𝕋) (st : LinearSys.VerifyZonoState 𝕋 n m) (kept : 𝕋)
      (out steps : List (LinearSys.AdaptiveSoundStep 𝕋 q)),
      LinearSys.step_adaptiveTrials s C cert emax red bmax N skip level fuel j i share st kept out
        = some steps →
      ∃ new, steps = out.reverse ++ new ∧ ∀ acc,
        LinearSys.step_verifyZonoStepsFloat A s u₀ MU C specs cert speed st
          (new.map fun r => ⟨r.Δt, r.sets.isSome, r.budget⟩) acc
        = some (acc.reverse ++ new.map fun r => r.sets.map fun S =>
          (S.1, specs.map (LinearSys.verifySpecHoldsFloat S.1))) := by -- --- PROOF ---
  intro fuel
  induction fuel with
  | zero =>
    intro j i share st kept out steps h
    simp only [LinearSys.step_adaptiveTrials] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    exact ⟨[], by simp [h], fun acc => by simp [LinearSys.step_verifyZonoStepsFloat]⟩
  | succ fuel ih =>
    intro j i share st kept out steps h
    simp only [LinearSys.step_adaptiveTrials] at h
    by_cases hj : 2 ^ N ≤ j
    · rw [if_pos hj, Option.some.injEq] at h
      exact ⟨[], by simp [h], fun acc => by simp [LinearSys.step_verifyZonoStepsFloat]⟩
    rw [if_neg hj] at h
    split at h
    rotate_left
    · -- a refused trial adds no step
      split_ifs at h
      exact ih j (i + 1) share st kept out steps h
    rename_i r st' kept' room htrial
    obtain ⟨L, hL, htr⟩ := Option.bind_eq_some_iff.mp htrial
    obtain ⟨z, hz, hst, -, -, hrΔ, hrb, hsets⟩ :=
      LinearSys.exists_mem_verifyZonoStepFloat_of_adaptiveTrial _ htr
    dsimp only at hst hrΔ hrb hsets
    subst hst
    obtain ⟨new, rfl, hnew⟩ := ih _ _ _ _ _ _ _ h
    refine ⟨r :: new, by simp, fun acc => ?_⟩
    -- the step is the grid's, the rest the later steps
    have hLv := hlev i L hL
    obtain ⟨hfull, hstep⟩ := LinearSys.aux_gridStep specs hLv hz
    have hg : (⟨r.Δt, r.sets.isSome, r.budget⟩ : LinearSys.VerifyGridStep 𝕋)
        = ⟨halfPow i T, LinearSys.step_adaptiveFull skip j (2 ^ (N - i)), halfPow i bmax⟩ := by
      rw [hrΔ, (LinearSys.aux_level hLv).1, hrb, hsets, Option.isSome_map, hfull]
    simp only [List.map_cons, LinearSys.step_verifyZonoStepsFloat]
    rw [hg, hstep]
    simp only [hnew, hsets, Option.map_map, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonotopePassFloat_eq_reachAdaptiveSoundFloat (A : Mat 𝕋 n n) (c : Vec 𝕋 n)
    (G : Mat 𝕋 n m) (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k) (GU : Mat 𝕋 k p) (C : Mat 𝕋 q n)
    (cert : Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)) (speed : Bool) (T emax : 𝕋) (N : ℕ)
    (skip : List (ℕ × ℕ)) (fuel : ℕ) (specs : List (LinearSys.VerifySpecSet 𝕋 q)) : -- --- CONCL ---
    ∀ steps ∈ LinearSys.reachAdaptiveSoundFloat A c G Bm uc GU C cert speed T emax N skip fuel,
      LinearSys.verifyZonotopePassFloat A c G Bm uc GU C specs cert speed
          (steps.map fun r => ⟨r.Δt, r.sets.isSome, r.budget⟩)
        = some (steps.map fun r => r.sets.map fun S =>
          (S.1, specs.map (LinearSys.verifySpecHoldsFloat S.1))) := by -- --- PROOF ---
  intro steps h
  replace h : LinearSys.reachAdaptiveSoundFloat A c G Bm uc GU C cert speed T emax N skip fuel
    = some steps := h
  unfold LinearSys.reachAdaptiveSoundFloat at h
  unfold LinearSys.verifyZonotopePassFloat
  dsimp only at h ⊢
  -- the same scales, boxes and start; then the trials
  by_cases hsc : (!(List.finRange n).all fun i => ltStrict FloatOps.zero
      ((MatExp.balanceScalesFloat A).sup i)) = true
  · rw [if_pos hsc] at h; simp at h
  rw [if_neg hsc] at h ⊢
  obtain ⟨new, hnew, heq⟩ := LinearSys.aux_trials_eq specs
    (fun i L hL => (LinearSys.adaptiveTable_eq_some hL).2) fuel 0 _ _ _ _ [] steps h
  simp only [List.reverse_nil, List.nil_append] at hnew
  subst hnew
  simpa using heq []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
