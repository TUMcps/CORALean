module

public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.LinCombOuter

@[expose] public section

/-!
# The enclosure of two zonotopes in CORA.cpp's order: outer enclosure

Every point of a segment between `Z₁` and `Z₂` lies in `Zonotope.encloseCut`: a permutation of the
generators changes no set, and the segment has no direction.

## Inputs
* `Z₁` – first zonotope
* `Z₂` – second zonotope

## Hypotheses
* none

## Conclusion
* segments in the enclosure
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem Zonotope.aux_index_bijective (l s : ℕ) (h : s ≤ l) : -- --- CONCL ---
    Function.Bijective fun j => Zonotope.step_encloseIndex l s j h := by -- --- PROOF ---
  refine Finite.injective_iff_bijective.1 fun a b hab => ?_
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  simp only [Zonotope.step_encloseIndex] at hab
  refine Fin.ext ?_
  show a = b
  split_ifs at hab <;> simp only [Fin.mk.injEq] at hab <;> omega

private theorem Zonotope.aux_encloseOrdered (L S : Zonotope (Vec 𝕋 n))
    (h : S.h ≤ L.h) : -- --- CONCL ---
    (L.linComb S).toSet ⊆ (Zonotope.step_encloseOrdered L S h).toSet := by -- --- PROOF ---
  rintro x ⟨y, ⟨β, hβ, hy⟩, z, hz, rfl⟩
  have hb := Zonotope.aux_index_bijective L.h S.h h
  refine ⟨y, ⟨fun j => β (Zonotope.step_encloseIndex L.h S.h j h), fun j => hβ _, ?_⟩, z, hz, rfl⟩
  rw [hy]
  exact congrArg (_ + ·) (Function.Bijective.sum_comp hb fun k => β k •
    (InflatedContSet.nominal (L.linComb S) : Real.Zonotope (Vec ℝ n)).G k).symm


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.encloseCut_outer (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Set.linComb Z₁.toSet Z₂.toSet ⊆ (Z₁.encloseCut Z₂).toSet := by -- --- PROOF ---
  rintro x ⟨a, ha, b, hb, lam, ⟨h0, h1⟩, rfl⟩
  unfold Zonotope.encloseCut
  split_ifs with h <;> rw [Zonotope.materialise_eq]
  · exact Zonotope.aux_encloseOrdered _ _ h
      (Zonotope.linComb_outer _ _ ⟨a, ha, b, hb, lam, ⟨h0, h1⟩, rfl⟩)
  · refine Zonotope.aux_encloseOrdered _ _ _ (Zonotope.linComb_outer _ _
      ⟨b, hb, a, ha, 1 - lam, ⟨by linarith, by linarith⟩, ?_⟩)
    show lam • a + (1 - lam) • b = (1 - lam) • b + (1 - (1 - lam)) • a
    rw [sub_sub_cancel, add_comm]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
