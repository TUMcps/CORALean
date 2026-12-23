module

public import CORALean.NN.Layers.Operations.SigmoidSecantRelaxation
public import CORALean.NN.Layers.Theorems.SigmoidExtremumRelaxationEncloses

@[expose] public section

/-!
# The sigmoid relaxation at the secant is sound

`sigmoidExtremumRelaxation_encloses` at the secant's slope; the margin is not negative.

## Inputs
* `k` – reduction depth of the exponential
* `w` – the margin's factor

## Hypotheses
* `hw` – the factor is not negative

## Conclusion
* the relaxation is sound for the sigmoid
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem sigmoidSecantRelaxation_encloses (k : ℕ) {w : 𝕋} (hw : 0 ≤ toReal w) : -- --- CONCL ---
    (sigmoidSecantRelaxation k w).Encloses Real.sigmoid := by -- --- PROOF ---
  refine ⟨fun {l u t} hl hu => ?_⟩
  have h := (sigmoidExtremumRelaxation_encloses (𝕋 := 𝕋) k
    (step_secantSlope (sigmoidEnclosure k))).sound hl hu
  refine h.trans (le_trans ?_ (add_le_addUp _ _))
  refine le_add_of_nonneg_right ?_
  -- the margin
  unfold step_secantMargin
  set m := (sigmoidExtremumRelaxation (𝕋 := 𝕋) k (step_secantSlope (sigmoidEnclosure k))).slope l u
  have h0 : 0 ≤ toReal (maximum (absolute l) (absolute u)) := by
    rw [toReal_maximum, toReal_absolute]; exact (abs_nonneg _).trans (le_max_left _ _)
  have h1 := mul_le_mulUp (absolute m) (maximum (absolute l) (absolute u))
  have h2 := add_le_addUp one (mulUp (absolute m) (maximum (absolute l) (absolute u)))
  rw [toReal_one] at h2
  rw [toReal_absolute] at h1
  have h3 := mul_nonneg (abs_nonneg (toReal m)) h0
  exact (mul_nonneg (by linarith) hw).trans (mul_le_mulUp _ _)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
