module

public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotopeBox
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSetOfAxes

@[expose] public section

/-!
# A `true` from `Zonotope.containsZonotopeBox` proves containment

In every row a nominal point of the inner set is within the outer radius of the outer center, so the
outer set holds it (`Zonotope.mem_nominalSet_of_axes`); the error keeps its box.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Hypotheses
* `h` – test returns true

## Conclusion
* inner zonotope is contained in the outer
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsZonotopeBox_sound {Z₂ Z₁ : Zonotope (Vec 𝕋 n)}
    (h : Z₂.containsZonotopeBox Z₁ = true) : -- --- CONCL ---
    Z₁.toSet ⊆ Z₂.toSet := by -- --- PROOF ---
  simp only [Zonotope.containsZonotopeBox, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨hax, hrow⟩, hE⟩ := h
  -- the checked conditions, read as reals
  have hax' : ∀ k i j, i ≠ j → toReal (Z₂.G k i) ≠ 0 → toReal (Z₂.G k j) = 0 := by
    intro k i j hij h0
    simp only [← ToRat.toReal_toRat] at h0 ⊢
    rcases hax k i j with h | h | h
    · exact absurd h hij
    · exact absurd (by exact_mod_cast h) h0
    · exact_mod_cast h
  have hrow' : ∀ i, |toReal (Z₁.c i) - toReal (Z₂.c i)| + ∑ j, |toReal (Z₁.G j i)|
      ≤ ∑ k, |toReal (Z₂.G k i)| := by
    intro i
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hrow i
  have hE' : ∀ i, toReal (Z₂.I_error.inf i) ≤ toReal (Z₁.I_error.inf i)
      ∧ toReal (Z₁.I_error.sup i) ≤ toReal (Z₂.I_error.sup i) := by
    intro i
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast hE i
  intro x hx
  obtain ⟨p, hp, e, he, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨α, hα, hp'⟩ := Zonotope.mem_nominalSet_iff.mp hp
  -- the same error; the nominal point is within the outer radius of the outer center
  refine Set.mem_add.mpr ⟨p, Zonotope.mem_nominalSet_of_axes hax' fun i => ?_, e, fun i =>
    ⟨le_trans (hE' i).1 (he i).1, le_trans (he i).2 (hE' i).2⟩, rfl⟩
  refine le_trans ?_ (hrow' i)
  rw [hp' i, show toReal (Z₁.c i) + ∑ j, toReal (Z₁.G j i) * α j - toReal (Z₂.c i)
      = (toReal (Z₁.c i) - toReal (Z₂.c i)) + ∑ j, toReal (Z₁.G j i) * α j by ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hα j)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
