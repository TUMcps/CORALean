module

public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.ContSet.Interval.Float.Theorems.SumTermsMatOuter
public import CORALean.ContSet.Zonotope.Float.Operations.OfOneParamPoly
public import CORALean.ContSet.Zonotope.Float.Theorems.OfEntryBoundsMatOuter
public import CORALean.ContSet.Zonotope.Real.Theorems.OfOneParamPolyContains

@[expose] public section

/-!
# The float `Zonotope.ofOneParamPoly` holds its polynomial and its rest

`Real.Zonotope.ofOneParamPoly_contains` puts the polynomial in the exact zonotope of its
coefficients (the halving of the proof of [1, Thm. 1]), whose center and generators lie between the
bounds that `Zonotope.ofEntryBoundsMat` rounds.

## Inputs
* `v` – interval matrices of the coefficients
* `V` – members of the coefficients
* `η` – degree of the polynomial
* `E` – box of the rest
* `e` – member of the rest
* `β` – argument of the polynomial

## Hypotheses
* `hv` – every coefficient lies in its interval matrix
* `he` – the rest lies in its box
* `hβ` – the parameter is in `[-1, 1]`

## Conclusion
* the polynomial at `β` plus the rest lies in the matrix zonotope

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.ofOneParamPoly_outer {v : ℕ → Interval (Mat 𝕋 n n)} {V : ℕ → Mat ℝ n n} {η : ℕ}
    {E : Interval (Mat 𝕋 n n)} {e : Mat ℝ n n} {β : ℝ} (hv : ∀ l ≤ η, V l ∈ (v l).toSet)
    (he : e ∈ E.toSet) (hβ : |β| ≤ 1) : -- --- CONCL ---
    ∑ l ∈ Finset.range (η + 1), β ^ l • V l + e
      ∈ (Zonotope.ofOneParamPoly v η E).toSet := by -- --- PROOF ---
  have hhalf : ∀ l ≤ η, (1 / 2 : ℝ) • V l
      ∈ (Interval.smul (half FloatOps.one) (half FloatOps.one) (v l)).toSet := fun l hl =>
    Interval.smul_outer (by rw [toReal_half, toReal_one]) (by rw [toReal_half, toReal_one]) _
      (hv l hl)
  refine Zonotope.ofEntryBoundsMat_outer (Real.Zonotope.ofOneParamPoly V η) E ?_ ?_
    (Set.add_mem_add (Real.Zonotope.ofOneParamPoly_contains V η hβ) he)
  · -- the center
    have h := Interval.sumTermsMat_outer (N := η / 2) (f := fun l =>
      Interval.smul (half FloatOps.one) (half FloatOps.one) (v (2 * (l + 1))))
      (F := fun l => (1 / 2 : ℝ) • V (2 * (l + 1))) fun l hl => hhalf _ (by omega)
    have e : ∑ l ∈ Finset.Icc 1 (η / 2), (1 / 2 : ℝ) • V (2 * l)
        = ∑ l ∈ Finset.range (η / 2), (1 / 2 : ℝ) • V (2 * (l + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun l => (1 / 2 : ℝ) • V (2 * l)) 0 (η / 2) 1]
      rfl
    exact Real.Interval.mem_mat_iff.mp
      (Interval.matPlus_outer _ _ (hv 0 (by omega)) (e ▸ h))
  · -- the generators
    intro k
    by_cases hk : Odd (k.val + 1)
    · simp only [Real.Zonotope.ofOneParamPoly, if_pos hk]
      exact Real.Interval.mem_mat_iff.mp (hv (k.val + 1) k.isLt)
    · simp only [Real.Zonotope.ofOneParamPoly, if_neg hk]
      exact Real.Interval.mem_mat_iff.mp (hhalf (k.val + 1) k.isLt)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
