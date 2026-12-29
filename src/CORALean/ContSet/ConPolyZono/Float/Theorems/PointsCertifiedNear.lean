module

public import CORALean.ContSet.ConPolyZono.Float.Operations.PointsCertified
public import CORALean.ContSet.ConPolyZono.Float.Definitions.Relaxed

@[expose] public section

/-!
# The points given for a constrained polynomial zonotope are points of it, up to a tolerance

## Inputs
* `cPZ` – constrained polynomial zonotope
* `tol` – the tolerance
* `P` – the points
* `X` – for each point its factors

## Hypotheses
* none

## Conclusion
* every point that is given lies in the set with its constraints relaxed by the tolerance
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.pointsCertified_near {cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)} {tol : 𝕋}
    {P : Array (Vec 𝕋 n)} {X : Array (Array 𝕋)} : -- --- CONCL ---
    ∀ S ∈ cPZ.pointsCertified tol P X, ∀ p ∈ S,
      toRealVec p ∈ cPZ.relaxed (toReal tol) := by -- --- PROOF ---
  intro S hS p hp
  simp only [ConPolyZono.pointsCertified, Option.mem_def, Option.ite_none_right_eq_some,
    Option.some.injEq, List.all_eq_true, List.mem_range] at hS
  obtain ⟨hall, rfl⟩ := hS
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hp
  have h := hall k hk
  simp only [ConPolyZono.step_near, ConPolyZono.step_monomials, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hα, hβ⟩, hc⟩, hy⟩ := h
  -- the same factors as real numbers
  refine ⟨fun j => ((ToRat.toRat ((X.getD k #[]).getD j zero) : ℚ) : ℝ),
    fun j => ((ToRat.toRat ((X.getD k #[]).getD (cPZ.p + j) zero) : ℚ) : ℝ),
    fun j => ?_, fun j => ?_, fun r => ?_, fun i => ?_⟩
  · simpa only [Rat.cast_abs, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (hα j)
  · simpa only [Rat.cast_abs, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (hβ j)
  · have := (Rat.cast_le (K := ℝ)).mpr (hc r)
    push_cast at this
    simpa only [ToRat.toReal_toRat] using this
  · have := (Rat.cast_le (K := ℝ)).mpr (hy i)
    push_cast at this
    simpa only [ToRat.toReal_toRat, toRealVec, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hk, Option.getD_some] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
