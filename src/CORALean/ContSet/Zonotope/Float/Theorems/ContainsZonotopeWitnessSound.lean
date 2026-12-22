module

public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotopeWitness
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A `true` from `Zonotope.containsZonotopeWitness` proves containment

A point of the first set is `c₁ + G₁ α + e` with `α` in the unit box and `e` in the first error
box. With the checked equalities it is `c₂ + G₂ (β + Γ α) + e`; the row sums keep `β + Γ α` in the
unit box, and `e` is in the second error box.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope
* `Γ` – witness matrix
* `β` – witness shift

## Hypotheses
* `h` – test returns true

## Conclusion
* inner zonotope is contained in the outer
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsZonotopeWitness_sound {Z₂ Z₁ : Zonotope (Vec 𝕋 n)}
    {Γ : Mat 𝕋 Z₂.h Z₁.h} {β : Vec 𝕋 Z₂.h}
    (h : Z₂.containsZonotopeWitness Z₁ Γ β = true) : -- --- CONCL ---
    Z₁.toSet ⊆ Z₂.toSet := by -- --- PROOF ---
  simp only [Zonotope.containsZonotopeWitness, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hG, hc⟩, hrow⟩, hE⟩ := h
  -- the checked conditions, read as reals
  have hG' : ∀ i j, toReal (Z₁.G j i) = ∑ k, toReal (Z₂.G k i) * toReal (Γ k j) := by
    intro i j
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hG i j
  have hc' : ∀ i, toReal (Z₁.c i) - toReal (Z₂.c i) = ∑ k, toReal (Z₂.G k i) * toReal (β k) := by
    intro i
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hc i
  have hrow' : ∀ k, |toReal (β k)| + ∑ j, |toReal (Γ k j)| ≤ 1 := by
    intro k
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hrow k
  have hE' : ∀ i, toReal (Z₂.I_error.inf i) ≤ toReal (Z₁.I_error.inf i)
      ∧ toReal (Z₁.I_error.sup i) ≤ toReal (Z₂.I_error.sup i) := by
    intro i
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hE i
  intro x hx
  obtain ⟨p, hp, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨α, hα, hp'⟩ := Zonotope.mem_nominalSet_iff.mp hp
  -- the coefficients of the outer set
  set γ : Fin Z₂.h → ℝ := fun k => toReal (β k) + ∑ j, toReal (Γ k j) * α j with hγ
  have hγ1 : ∀ k, |γ k| ≤ 1 := by
    intro k
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add le_rfl ?_) (hrow' k))
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hα j)
  have he₂ : e ∈ (I_error Z₂).toSet := fun i =>
    ⟨le_trans (hE' i).1 (he i).1, le_trans (he i).2 (hE' i).2⟩
  refine Set.mem_add.mpr ⟨p, ?_, e, he₂, rfl⟩
  refine Zonotope.mem_nominalSet_iff.mpr ⟨γ, hγ1, fun i => ?_⟩
  have hsum : ∑ k, toReal (Z₂.G k i) * γ k
      = (∑ k, toReal (Z₂.G k i) * toReal (β k)) + ∑ j, toReal (Z₁.G j i) * α j := by
    simp only [hγ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, hG' i, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [hp' i, hsum, ← hc' i]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
