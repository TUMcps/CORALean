module

public import CORALean.ContSet.Zonotope.Float.Operations.ZonotopeNormAt
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsDotLeDirReach

@[expose] public section

/-!
# One direction bounds the zonotope norm

`Zonotope.zonotopeNormAt` is at most `s` for every coefficient vector `γ` with `G γ = p` and `|γ_j|
≤ s`, whatever the direction: a lower bound of `‖p‖_Z`.

## Inputs
* `Z` – zonotope
* `p` – point
* `a` – direction
* `γ` – coefficients of the generators
* `s` – bound of the coefficients

## Hypotheses
* `hγ` – the coefficients reach the point
* `hs0` – the bound is not negative
* `hs` – the coefficients are within the bound

## Conclusion
* bound at most the norm
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every direction's bound is at most the norm of a coefficient vector reaching `p`. -/
theorem Zonotope.zonotopeNormAt_le (Z : Zonotope (Vec 𝕋 (n + 1))) (p a : Vec 𝕋 (n + 1))
    (γ : Fin Z.h → ℝ) (hγ : ∀ k, ∑ j, toReal (Z.G j k) * γ j = toReal (p k)) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : ∀ j, |γ j| ≤ s) : -- --- CONCL ---
    toReal (Z.zonotopeNormAt p a) ≤ s := by -- --- PROOF ---
  unfold Zonotope.zonotopeNormAt
  split_ifs with hr
  · have hr' : 0 < toReal (Z.dirReach a) := by
      simpa [toReal_zero] using toReal_lt_of_ltStrict hr
    have hab := Zonotope.abs_dot_le_dirReach Z a p γ hγ s hs0 hs
    have h1 := dotDown_le a p
    have h2 := le_dotUp a p
    rw [toReal_maximum]
    refine max_le ?_ ?_
    · refine le_trans (divDown_le_div _ _ hr') ?_
      rw [div_le_iff₀ hr']
      linarith [le_abs_self (∑ k, toReal (a k) * toReal (p k))]
    · refine le_trans (divDown_le_div _ _ hr') ?_
      rw [div_le_iff₀ hr', toReal_neg]
      linarith [neg_abs_le (∑ k, toReal (a k) * toReal (p k))]
  · rw [toReal_zero]; exact hs0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
