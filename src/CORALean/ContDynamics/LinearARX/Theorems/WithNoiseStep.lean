module

public import CORALean.ContDynamics.LinearARX.Operations.WithNoise
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A run with output noise is a run of the extended model

The inputs of the extended model give the inputs of the model plus the noise of the step itself.

## Inputs
* `sys` – ARX system
* `u` – input signal
* `v` – noise signal
* `k` – time point

## Hypotheses
* none

## Conclusion
* the inputs' part of the extended model is that of the model plus the noise
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearARX.withNoise_step (sys : LinearARX 𝕋 q m p) (u : ℕ → Vec ℝ m) (v : ℕ → Vec ℝ q)
    (k : ℕ) : -- --- CONCL ---
    ∑ j : Fin (p + 1), toRealMat (sys.withNoise.Bbar j) *ᵥ Fin.append (u (k - j)) (v (k - j))
      = ∑ j : Fin (p + 1), toRealMat (sys.Bbar j) *ᵥ u (k - j) + v k := by -- --- PROOF ---
  -- one lag: the noise enters at the lag 0 only
  have h : ∀ j : Fin (p + 1),
      toRealMat (sys.withNoise.Bbar j) *ᵥ Fin.append (u (k - j)) (v (k - j))
        = toRealMat (sys.Bbar j) *ᵥ u (k - j) + if j = 0 then v k else 0 := fun j => by
    funext i
    simp only [mulVec, dotProduct, Fin.sum_univ_add, toRealMat, LinearARX.withNoise,
      Fin.append_left, Fin.append_right, Pi.add_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · by_cases hj : j = 0
      · subst hj; simp [toReal_one]
      · have : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hj, this, toReal_zero]
    · intro l _ hl
      rw [if_neg fun h => hl h.2.symm, toReal_zero, zero_mul]
    · simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
