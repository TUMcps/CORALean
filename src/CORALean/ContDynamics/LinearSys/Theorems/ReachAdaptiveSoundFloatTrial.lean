module

public import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveSoundFloat

@[expose] public section

/-!
# An accepted trial of the sound adaptive reach is the proved step

`LinearSys.step_adaptiveTrial` only reads errors off `LinearSys.verifyZonoStepFloat` and refuses or
accepts: an accepted trial returns that step's state and output sets, on the cells and with the
size and the budget it was given.

## Inputs
* `s` – float scales
* `C` – float output matrix
* `cert` – checked Lyapunov weight, if any
* `emax` – bound on the errors
* `red` – the reduction's bound at the horizon
* `share` – share of the horizon behind the step
* `budget` – budget of the reduction
* `kept` – kept error before the step
* `full` – whether the sets are computed
* `j` – first cell
* `w` – number of cells
* `L` – enclosures of the step size
* `st` – state before the step

## Hypotheses
* none

## Conclusion
* the trial's state, cells, size, budget and sets are the proved step's
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m p q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.exists_mem_verifyZonoStepFloat_of_adaptiveTrial {s : Vec 𝕋 n} {C : Mat 𝕋 q n}
    {cert : Option (Krylov.LyapunovCertificateFloat 𝕋)} {emax red share budget kept : 𝕋}
    {full : Bool} {j w : ℕ} {L : LinearSys.VerifyZonoLevel 𝕋 n p}
    {st : LinearSys.VerifyZonoState 𝕋 n m} : -- --- CONCL ---
    ∀ o ∈ LinearSys.step_adaptiveTrial s C cert emax red full j w share budget L st kept,
      ∃ r ∈ LinearSys.verifyZonoStepFloat s C cert full budget L st, o.2.1 = r.state ∧
        o.1.start = j ∧ o.1.width = w ∧ o.1.Δt = L.Δt ∧ o.1.budget = budget ∧
        o.1.sets = r.sets.map Prod.snd := by -- --- PROOF ---
  intro o h
  replace h : LinearSys.step_adaptiveTrial s C cert emax red full j w share budget L st kept
    = some o := h
  unfold LinearSys.step_adaptiveTrial at h
  split at h
  · simp at h
  rename_i r hr
  dsimp only at h
  split_ifs at h
  -- a step without sets, then one with sets
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl, by simp [hs]⟩
  · rename_i hs
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨r, hr, rfl, rfl, rfl, rfl, rfl, by simp [hs]⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
