module

public import CORALean.ContSet.ConPolyZono.Float.Operations.MinkDiffV
public import CORALean.ContSet.ConPolyZono.Float.Theorems.DependentExact
public import CORALean.ContSet.ConPolyZono.Float.Theorems.IntersectionOuter
public import CORALean.ContSet.ConPolyZono.Float.Theorems.PlusOuter
public import CORALean.ContSet.Conversion.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `ConPolyZono.minkDiffV` encloses the difference

A point of the difference lies in every translate of the minuend, so it survives every cut.

## Inputs
* `cPZ` – minuend
* `V` – the vertices of the subtrahend

## Hypotheses
* none

## Conclusion
* every `x` with `x + vᵢ` in the minuend for all vertices is in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A cut with every set of a list keeps a point that lies in all of them. -/
private theorem ConPolyZono.aux_mem_cuts {x : Vec ℝ n} : -- --- CONCL ---
    ∀ {m : ℕ} (S : Fin m → ConPolyZono 𝕋 (Vec 𝕋 n)) (R : ConPolyZono 𝕋 (Vec 𝕋 n)),
      x ∈ R.toSet → (∀ i, x ∈ (S i).toSet) →
      x ∈ (Fin.foldl m (fun R i => R.intersection (S i)) R).toSet := by -- --- PROOF ---
  intro m
  induction m with
  | zero => intro S R hR _; simpa using hR
  | succ m ih =>
    intro S R hR hS
    rw [Fin.foldl_succ]
    exact ih (fun i => S i.succ) _ (ConPolyZono.intersection_outer _ _ ⟨hR, hS 0⟩) fun i => hS _


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.minkDiffV_outer (cPZ : ConPolyZono 𝕋 (Vec 𝕋 n))
    (V : Fin (k + 1) → Vec 𝕋 n) : -- --- CONCL ---
    {x | ∀ i, x + toRealVec (V i) ∈ cPZ.toSet} ⊆ (cPZ.minkDiffV V).toSet := by -- --- PROOF ---
  intro x hx
  -- the point lies in every translate
  have hmoved : ∀ i, x ∈ (cPZ.dependent.plus (Zonotope.point (-(V i))).conPolyZono).toSet := by
    intro i
    refine ConPolyZono.plus_outer _ _
      ⟨x + toRealVec (V i), ?_, toRealVec (-(V i)), ?_, ?_⟩
    · rw [← ConPolyZono.dependent_exact]
      exact hx i
    · refine Zonotope.conPolyZono_contains _ ?_
      rw [Zonotope.toSet_point]
      rfl
    · show x + toRealVec (V i) + toRealVec (-(V i)) = x
      rw [toRealVec_neg, add_neg_cancel_right]
  exact ConPolyZono.aux_mem_cuts _ _ (hmoved 0) fun i => hmoved _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
