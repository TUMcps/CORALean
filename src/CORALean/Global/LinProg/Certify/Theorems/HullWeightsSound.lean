module

public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.LinProg.Certify.Operations.HullWeights
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Exact weights put a point in the convex hull

The weights `hullWeights` returns are nonnegative, sum to one and combine points of the cloud to
`x`, decided over ℚ, hence over ℝ.

## Inputs
* `points` – the points
* `x` – the point
* `support` – the support, whoever proposed it

## Hypotheses
* none

## Conclusion
* if `hullWeights` returns weights, `x` is in the convex hull of the points
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- =======================================  MAIN THEOREM  ======================================= --

theorem hullWeights_sound {points : Array (Array 𝕋)} {x : Array 𝕋}
    {support : List ℕ} : -- --- CONCL ---
    ∀ w ∈ hullWeights points x support,
      hullPoint x.size x ∈
        convexHull ℝ (hullPoint x.size '' {v | v ∈ points}) := by -- --- PROOF ---
  -- the four conditions of the weights
  intro w h
  unfold hullWeights at h
  have h' := (Option.filter_eq_some_iff.mp (Option.mem_def.mp h)).2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hs, h0⟩, h1⟩, hx⟩ := h'
  -- the point is the combination of the points of the support
  have hcomb : hullPoint x.size x = ∑ k : Fin support.length, ((w.getD k 0 : ℚ) : ℝ) •
      hullPoint x.size (points.getD (support.getD k 0) #[]) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hullPoint, ← ToRat.toReal_toRat]
    exact_mod_cast (hx i).symm
  rw [hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => Rat.cast_nonneg.mpr (h0 k))
    (by exact_mod_cast h1) fun k _ => subset_convexHull ℝ _ ⟨_, ?_, rfl⟩
  have hk := hs (support.getD k 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt]
    exact List.getElem_mem _)
  show points.getD (support.getD k 0) #[] ∈ points
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
  exact Array.getElem_mem hk

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
