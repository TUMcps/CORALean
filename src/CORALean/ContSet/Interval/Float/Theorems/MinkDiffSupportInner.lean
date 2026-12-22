module

public import CORALean.ContSet.ContSet.Interfaces
public import CORALean.ContSet.Interval.Float.Operations.MinkDiffSupport
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# `Interval.minkDiffSupport` is an inner approximation

Every point of the result plus every point of the subtrahend lies in the minuend.

## Inputs
* `I` – the minuend box

## Hypotheses
* `up` – upper bounds of `x i` over the subtrahend
* `down` – upper bounds of `-x i` over the subtrahend

## Conclusion
* the result lies in the Minkowski difference
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ} {S : Set (Vec ℝ n)}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.minkDiffSupport_inner (I : Interval (Vec 𝕋 n))
    (up : ∀ i, FloatBound 𝕋 S (LinearMap.proj i))
    (down : ∀ i, FloatBound 𝕋 S (-LinearMap.proj i)) : -- --- CONCL ---
    (I.minkDiffSupport up down).toSet ⊆ minkowskiDiff I.toSet S := by -- --- PROOF ---
  intro x hx y hy
  refine Interval.mem_vec_iff.mpr fun i => ?_
  obtain ⟨hlo, hhi⟩ := Interval.mem_vec_iff.mp hx i
  -- the two support bounds at `y`
  have h1 := (up i).le y hy
  have h2 := (down i).le y hy
  simp only [LinearMap.neg_apply, LinearMap.proj_apply] at h1 h2
  -- and the inward rounding of the two ends
  have h3 := add_le_addUp (I.inf i) (down i).val
  have h4 := subDown_le_sub (I.sup i) (up i).val
  simp only [Interval.minkDiffSupport] at hlo hhi
  exact ⟨by simp only [Pi.add_apply]; linarith, by simp only [Pi.add_apply]; linarith⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
