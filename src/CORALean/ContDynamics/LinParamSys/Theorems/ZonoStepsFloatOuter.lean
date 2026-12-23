module

public import CORALean.ContDynamics.LinParamSys.Operations.ZonoStepsFloat
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbErrorOuter

@[expose] public section

/-!
# The steps hold a run that every step carries along

If the state at `t` is `Φ x(t - Δ) + p` with `Φ ∈ E` and `p ∈ P`, the first window holds the run on
`[0, Δ]` and `T` its start, then window `k` holds it on `[kΔ, (k+1)Δ]` and the set at the end of the
step the state there. The matrix `Φ` may depend on the time, as for varying parameters.

## Inputs
* `E` – transition over a step
* `P` – input solution of a step
* `ρ` – zonotope order
* `N` – number of steps
* `T` – initial set
* `R` – first window
* `x` – run
* `Δ` – step size
* `H` – horizon

## Hypotheses
* `hΔ` – step nonnegative
* `hH` – the steps end by the horizon
* `hstep` – every step is a member of `E` plus a member of `P`
* `hT` – the initial state is in `T`
* `hR` – the first window holds the run on the first step

## Conclusion
* the sets of every step hold the run
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float
open Matrix ContSet ContSetLike

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The steps from step `j` on. -/
private theorem aux_steps {E : Zonotope (Mat 𝕋 n n)} {P : Zonotope (Vec 𝕋 n)} {ρ : ℕ}
    {x : ℝ → Vec ℝ n} {Δ H : ℝ}
    (hstep : ∀ (R : Zonotope (Vec 𝕋 n)) (t : ℝ), Δ ≤ t → t ≤ H → x (t - Δ) ∈ R.toSet →
      x t ∈ (LinParamSys.step_zonoNext E P ρ R).toSet)
    (hΔ : 0 ≤ Δ) (N : ℕ) {T R : Zonotope (Vec 𝕋 n)} {j : ℕ} (hH : ((j + N : ℕ) : ℝ) * Δ ≤ H)
    (hT : x ((j : ℝ) * Δ) ∈ T.toSet)
    (hR : ∀ t ∈ Set.Icc ((j : ℝ) * Δ) (((j : ℝ) + 1) * Δ), t ≤ H → x t ∈ R.toSet)
    : -- --- CONCL ---
    ∀ (k : ℕ) (hk : k < (LinParamSys.zonoStepsFloat E P ρ N T R).length),
        x ((((j + k : ℕ) : ℝ) + 1) * Δ) ∈ (LinParamSys.zonoStepsFloat E P ρ N T R)[k].Rtp.toSet ∧
        ∀ t ∈ Set.Icc (((j + k : ℕ) : ℝ) * Δ) ((((j + k : ℕ) : ℝ) + 1) * Δ),
          x t ∈ (LinParamSys.zonoStepsFloat E P ρ N T R)[k].Rti.toSet := by -- --- PROOF ---
  induction N generalizing T R j with
  | zero => exact fun k hk => by simp [LinParamSys.zonoStepsFloat] at hk
  | succ N ih =>
    have hNΔ : 0 ≤ (N : ℝ) * Δ := by positivity
    have hj0 : 0 ≤ (j : ℝ) * Δ := by positivity
    push_cast at hH
    have hend : ((j : ℝ) + 1) * Δ ≤ H := by nlinarith
    -- the set at the end of the step
    have hT' : x (((j + 1 : ℕ) : ℝ) * Δ) ∈ (LinParamSys.step_zonoNext E P ρ T).toSet := by
      push_cast
      refine hstep T _ (by linarith) hend ?_
      rwa [show ((j : ℝ) + 1) * Δ - Δ = j * Δ by ring]
    -- the rest, whose first window is one after `R`
    have h := ih (T := LinParamSys.step_zonoNext E P ρ T)
      (R := LinParamSys.step_zonoNext E P ρ R) (j := j + 1)
      (by push_cast; linarith) hT' (fun s hs hsH => by
        push_cast at hs
        refine hstep R s (by linarith [hs.1]) hsH (hR _ ⟨by linarith [hs.1], ?_⟩ (by linarith))
        linarith [hs.2])
    rintro (_ | k) hk
    · -- the step itself
      exact ⟨by simpa [LinParamSys.zonoStepsFloat] using hT', fun t ht => hR t (by simpa using ht)
        ((by simpa using ht.2 : t ≤ ((j : ℝ) + 1) * Δ).trans hend)⟩
    · have h := h k (by simpa [LinParamSys.zonoStepsFloat] using hk)
      rw [show j + 1 + k = j + (k + 1) by omega] at h
      simpa [LinParamSys.zonoStepsFloat] using h


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.zonoStepsFloat_outer {E : Zonotope (Mat 𝕋 n n)} {P : Zonotope (Vec 𝕋 n)}
    {ρ : ℕ} {N : ℕ} {T R : Zonotope (Vec 𝕋 n)} {x : ℝ → Vec ℝ n} {Δ H : ℝ} (hΔ : 0 ≤ Δ)
    (hH : (N : ℝ) * Δ ≤ H) (hstep : ∀ t, Δ ≤ t → t ≤ H →
      ∃ Φ ∈ E.toSet, ∃ p ∈ P.toSet, x t = Φ *ᵥ x (t - Δ) + p)
    (hT : x 0 ∈ T.toSet) (hR : ∀ t ∈ Set.Icc 0 Δ, t ≤ H → x t ∈ R.toSet) : -- --- CONCL ---
    ∀ (k : ℕ) (hk : k < (LinParamSys.zonoStepsFloat E P ρ N T R).length),
        x (((k : ℝ) + 1) * Δ) ∈ (LinParamSys.zonoStepsFloat E P ρ N T R)[k].Rtp.toSet ∧
        ∀ t ∈ Set.Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ),
          x t ∈ (LinParamSys.zonoStepsFloat E P ρ N T R)[k].Rti.toSet := by -- --- PROOF ---
  have h := aux_steps (E := E) (P := P) (ρ := ρ) (x := x) (Δ := Δ) (H := H) (T := T) (R := R)
    (j := 0) (fun R t ht htH hx => ?_) hΔ N (by simpa using hH) (by simpa using hT)
    (fun t ht htH => hR t (by simpa using ht) htH)
  · simpa using h
  -- one step: the product, the sum, the error box as generators and the reduction all enclose
  obtain ⟨Φ, hΦ, p, hp, hxt⟩ := hstep t ht htH
  rw [hxt]
  set S := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R ⊞ P
  exact Reduce.reduce_outer S.absorbError ρ (Zonotope.absorbError_outer S (Plus.plus_outer
    (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R) P (Set.add_mem_add
      (Mtimes.mtimes_outer (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R
        (Set.mem_iUnion₂.mpr ⟨Φ, hΦ, ⟨_, hx, rfl⟩⟩)) hp)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
