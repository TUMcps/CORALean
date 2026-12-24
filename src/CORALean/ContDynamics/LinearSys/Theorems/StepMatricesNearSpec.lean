module

public import CORALean.ContDynamics.LinearSys.Operations.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.Theorems.ExpMemExpSquaringFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExpRemainderMatLeExpRemainderSquaringFloat
public import CORALean.ContDynamics.LinearSys.Theorems.HalvingsFloatSpec
public import CORALean.ContDynamics.LinearSys.Theorems.TaylorMatricesFloatOuter

@[expose] public section

/-!
# The matrices of one step: what they enclose

For every result of `LinearSys.stepMatricesNear` the step is positive, `W` bounds the remainder of
the exponential, `E` holds `e^{AΔt}`, and `F`, `G` hold the distances of `e^{At}` and of its
integral from the chords, for every `t` of the step.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order

## Hypotheses
* none

## Conclusion
* enclosures of the exact matrices
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.stepMatricesNear_spec (sys : LinearSys 𝕋 n) {Δt : 𝕋} {η : ℕ} : -- --- CONCL ---
    ∀ M ∈ sys.stepMatricesNear Δt η, 0 < toReal Δt ∧ (∃ m, η = m + 2) ∧
      (∀ j k, Real.MatExp.expRemainderMat (toRealMat sys.A) (toReal Δt) η j k ≤ toReal (M.W j k)) ∧
      exp (toReal Δt • toRealMat sys.A) ∈ M.E.toSet ∧
      ∀ t, 0 ≤ t → t ≤ toReal Δt →
        exp (t • toRealMat sys.A) - 1 - (t / toReal Δt) • (exp (toReal Δt • toRealMat sys.A) - 1)
          ∈ M.F.toSet ∧
        Real.MatExp.expIntegral (toRealMat sys.A) t
          - (t / toReal Δt) • Real.MatExp.expIntegral (toRealMat sys.A) (toReal Δt)
          ∈ M.G.toSet := by -- --- PROOF ---
  intro M hM
  rw [Option.mem_def] at hM
  unfold LinearSys.stepMatricesNear at hM
  simp only [Option.bind_eq_bind, Option.pure_def] at hM
  split at hM
  · simp at hM
  rename_i hc
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 : 0 < toReal Δt := by have := toReal_lt_of_ltStrict hc.1; rwa [toReal_zero] at this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc.2
  -- the corrections and the halvings exist
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hM
  obtain ⟨T, hT, s, hs, rfl⟩ := hM
  refine ⟨h0, ⟨m, rfl⟩, ?_, ?_, fun t h1 h2 => sys.taylorMatricesFloat_outer h0 h1 h2 T hT⟩
  · simp only [LinearSys.taylorMatricesFloat, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hT
    obtain ⟨s', hs', rfl⟩ := hT
    rw [Interval.materialiseMat_eq]
    exact LinearSys.expRemainderMat_le_expRemainderSquaringFloat sys (m + 2) s'
      (LinearSys.halvingsFloat_spec (η := 16) (by norm_num) s' hs')
  · show _ ∈ (sys.expSquaringFloat Δt Δt 16 s).materialiseMat.toSet
    rw [Interval.materialiseMat_eq]
    exact sys.exp_mem_expSquaringFloat (LinearSys.halvingsFloat_spec (η := 16) (by norm_num) s hs)
      le_rfl le_rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
