module

public import CORALean.ContSet.ConPolyZono.Float.Operations.ContainsCertified
public import CORALean.ContSet.ConPolyZono.Float.Theorems.MemNominalSet
public import CORALean.ContSet.PolyZonotope.Float.Theorems.ZeroCertifiedSound
public import CORALean.ContSet.PolyLevelSet.Float.Theorems.MemToSetIffOfEqUnit
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A point with proved factors is in the constrained polynomial zonotope

The common zero is a vector of factors whose point is `y` and which meets every constraint.

## Inputs
* `cPZ` – constrained polynomial zonotope
* `y` – point
* `hints` – candidates

## Hypotheses
* `h` – one of them is certified

## Conclusion
* the point is in the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A monomial in the first variables, and one in the others. -/
private theorem aux_split {p q : ℕ} (v : Fin (p + q) → ℝ) (e : Fin p → ℕ) (f : Fin q → ℕ) :
    ∏ j, v j ^ (Fin.addCases e f j : ℕ) =
      (∏ k, v (Fin.castAdd q k) ^ e k) * ∏ k, v (Fin.natAdd p k) ^ f k := by
  simp [Fin.prod_univ_add]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConPolyZono.containsCertified_sound {cPZ : ConPolyZono 𝕋 (Vec 𝕋 n)} {y : Vec 𝕋 n}
    {hints : List (Array ℚ × Array ℕ × Array (Array ℚ))}
    (h : cPZ.containsCertified y hints = true) : -- --- CONCL ---
    toRealVec y ∈ InflatedContSet.nominalSet cPZ := by -- --- PROOF ---
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp h
  obtain ⟨v, hv, h0⟩ := zeroCertified_sound ha
  refine ConPolyZono.mem_nominalSet_iff.mpr ⟨fun k => v (Fin.castAdd _ k),
    fun j => v (Fin.natAdd _ j), fun k => hv _, fun j => hv _, ?_, fun i => ?_⟩
  -- the constraints
  · refine (PolyLevelSet.mem_toSet_iff_of_eq_unit cPZ.cons_eq cPZ.cons_dom).mpr
      ⟨fun k => hv _, fun r => ?_⟩
    have := h0 (Fin.natAdd n r)
    simp only [ConPolyZono.step_rows, Fin.addCases_right, List.map_cons, List.sum_cons,
      List.map_ofFn, List.sum_ofFn, Function.comp_def, aux_split, ToRat.toReal_toRat,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Rat.cast_neg] at this
    refine le_trans (le_of_eq ?_) (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero]
    exact (neg_add_eq_zero.mp this).symm
  -- the point
  · have := h0 (Fin.castAdd _ i)
    have hunit : ∀ j : Fin cPZ.qI, ∏ k, v (Fin.natAdd cPZ.p k) ^ (if k = j then 1 else 0) =
        v (Fin.natAdd cPZ.p j) := fun j => by
      rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    simp only [ConPolyZono.step_rows, Fin.addCases_left, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_def, aux_split,
      ToRat.toReal_toRat, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_mul,
      Rat.cast_sub, hunit] at this
    simp only [toRealVec, Real.PolyZonotope.monomial]
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
