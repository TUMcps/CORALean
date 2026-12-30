module

public import CORALean.ContSet.Zonotope.Float.Operations.HausdorffDistBoxNaiveSq
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `hausdorffDistBoxNaiveSq` bounds the distance from the box to the zonotope

Every point of the box of the zonotope is within the root of the value of its center, a point of
the zonotope. The zonotope lies in the box, so the root bounds the Hausdorff distance of the two.

## Inputs
* `Z` – zonotope
* `x` – point

## Hypotheses
* `hI` – the error box holds `0`
* `hx` – `x` lies in the box of `Z`, `|x i - c i| ≤ Σₖ |G k i|`

## Conclusion
* the squared distance to the center is at most the value
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.hausdorffDistBoxNaiveSq_ge (Z : Zonotope (Vec 𝕋 n))
    (hI : ∀ i, toReal (Z.I_error.inf i) ≤ 0 ∧ 0 ≤ toReal (Z.I_error.sup i)) (x : Vec ℝ n)
    (hx : ∀ i, |x i - toReal (Z.c i)| ≤ ∑ k, |toReal (Z.G k i)|) : -- --- CONCL ---
    ∑ i, (x i - toReal (Z.c i)) ^ 2 ≤ toReal Z.hausdorffDistBoxNaiveSq := by -- --- PROOF ---
  refine sq_sum_le_sqSumUp fun i => (hx i).trans ?_
  -- the radius from above, and the two ends of the box around the center
  have hr : ∑ k, |toReal (Z.G k i)| ≤ toReal (radius (fun i j => Z.G j i) i) := by
    simpa only [radius, toReal_absolute] using sum_le_sumUp fun k => absolute (Z.G k i)
  have hinf : toReal (Z.interval.inf i) ≤
      toReal (Z.c i) - toReal (radius (fun i j => Z.G j i) i) := by
    have h₁ := addDown_le_add (subDown (Z.c i) (radius (fun i j => Z.G j i) i)) (Z.I_error.inf i)
    have h₂ := subDown_le_sub (Z.c i) (radius (fun i j => Z.G j i) i)
    have h₃ := (hI i).1
    simp only [Zonotope.interval]
    linarith
  have hsup : toReal (Z.c i) + toReal (radius (fun i j => Z.G j i) i) ≤
      toReal (Z.interval.sup i) := by
    have h₁ := add_le_addUp (addUp (Z.c i) (radius (fun i j => Z.G j i) i)) (Z.I_error.sup i)
    have h₂ := add_le_addUp (Z.c i) (radius (fun i j => Z.G j i) i)
    have h₃ := (hI i).2
    simp only [Zonotope.interval]
    linarith
  have h := sub_le_subUp (Z.interval.sup i) (Z.interval.inf i)
  rw [toReal_half]
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
