module

public import CORALean.ContSet.Conversion.Real.Theorems.ZonotopeHPolytopeFacetsExact
public import CORALean.ContSet.Conversion.Real.Theorems.ZonotopeMemHPolytopeFacetsIff
public import CORALean.ContSet.Zonotope.Float.Operations.ContainsZonotopeFullDim
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# A `true` from `Zonotope.containsZonotopeFullDim` proves containment

A generator off the plane of `n - 1` others shows that the outer set spans the space, so its facets
describe it exactly (`Real.Zonotope.hPolytopeFacets_exact`, [1, Thm. 2]). The rational normals are
the facet normals. Along each one a point of the inner set is within the shift of the centers and
the inner radius of the outer center, which the test bounds.

## Inputs
* `Z₂` – outer zonotope
* `Z₁` – inner zonotope

## Hypotheses
* `h` – test returns true

## Conclusion
* inner zonotope is contained in the outer

## References

* [1] [M. Althoff. "On Computing the Minkowski Difference of Zonotopes". arXiv preprint
      arXiv:1512.02794,
      2015.](../../../../../../references/2015/althoff-arxiv-minkowski-difference.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise SoundFloatArithmetic InflatedContSet Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The rational normal is the real one. -/
private theorem aux_normal (Z : Zonotope (Vec 𝕋 (m + 1))) (l : List (Fin Z.h)) (h : l.length = m)
    (i : Fin (m + 1)) : -- --- CONCL ---
    ((Z.step_normalRat l h i : ℚ) : ℝ)
      = Z.nominal.facetNormal (fun j => l.get ⟨j, by omega⟩) i := by -- --- PROOF ---
  rw [Zonotope.step_normalRat, detLaplace_eq, Real.Zonotope.facetNormal, nCross, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  congr 1
  rw [← Rat.coe_castHom, RingHom.map_det]
  congr 1
  ext a b
  exact ToRat.toReal_toRat _


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.containsZonotopeFullDim_sound {Z₂ Z₁ : Zonotope (Vec 𝕋 (m + 1))}
    (h : Z₂.containsZonotopeFullDim Z₁ = true) : -- --- CONCL ---
    Z₁.toSet ⊆ Z₂.toSet := by -- --- PROOF ---
  simp only [Zonotope.containsZonotopeFullDim, Bool.and_eq_true] at h
  obtain ⟨⟨hrank, hfac⟩, hE⟩ := h
  -- the generators span
  have hspan : Submodule.span ℝ (Set.range Z₂.nominal.G) = ⊤ := by
    obtain ⟨l, -, hl⟩ := List.any_eq_true.mp hrank
    split at hl
    case isFalse => simp at hl
    rename_i hlen
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hl
    have hk := of_decide_eq_true hk
    -- the product is the determinant of the generator beside the others
    let H : Mat ℝ (m + 1) m := Matrix.of fun i j => Z₂.nominal.G (l.get ⟨j, by omega⟩) i
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i => Fin.cons (Z₂.nominal.G k i) (H i)
    have hB : B.det ≠ 0 := by
      rw [← dotProduct_nCross H (Z₂.nominal.G k)]
      intro h0
      refine hk ?_
      rw [← Rat.cast_eq_zero (α := ℝ)]
      push_cast
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, aux_normal, ToRat.toReal_toRat]
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- it is not zero: the columns are independent, so they span
    have hli := Matrix.linearIndependent_cols_of_det_ne_zero hB
    have ht := hli.span_eq_top_of_card_eq_finrank' (by simp)
    rw [eq_top_iff, ← ht]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ⟨k, ?_⟩ (fun j => ⟨l.get ⟨j, by omega⟩, ?_⟩) a <;> ext i <;>
      simp [B, H, Matrix.col, Matrix.transpose]
  -- the error boxes nest
  have hE' : ∀ i, toReal (Z₂.I_error.inf i) ≤ toReal (Z₁.I_error.inf i)
      ∧ toReal (Z₁.I_error.sup i) ≤ toReal (Z₂.I_error.sup i) := by
    intro i
    have := of_decide_eq_true (List.all_eq_true.mp hE i (List.mem_finRange i))
    simp only [← ToRat.toReal_toRat]
    exact_mod_cast this
  intro x hx
  obtain ⟨p, hp, e, he, rfl⟩ := Set.mem_add.mp hx
  refine Set.mem_add.mpr ⟨p, ?_, e, fun i =>
    ⟨le_trans (hE' i).1 (he i).1, le_trans (he i).2 (hE' i).2⟩, rfl⟩
  obtain ⟨α, hα, hp'⟩ := Zonotope.mem_nominalSet_iff.mp hp
  -- some generator is not zero
  have hG : ¬∀ j, Z₂.nominal.G j = 0 := by
    intro h0
    have hsub : Set.range Z₂.nominal.G ⊆ {0} := by
      rintro _ ⟨j, rfl⟩
      exact h0 j
    have hbot := Submodule.span_mono (R := ℝ) hsub
    rw [hspan, Submodule.span_singleton_eq_bot.mpr rfl, top_le_iff] at hbot
    exact bot_ne_top hbot
  show p ∈ Z₂.nominal.toSet
  rw [← Real.Zonotope.hPolytopeFacets_exact _ hspan, Real.Zonotope.mem_hPolytopeFacets_iff _ hG]
  intro v hv
  -- a row is the scaled normal of a list
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  obtain ⟨⟨l, hl⟩, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  have hlen := (List.mem_sublistsLen.mp hl).2
  have hchk := List.all_eq_true.mp hfac l hl
  rw [dif_pos hlen] at hchk
  have hchk := of_decide_eq_true hchk
  set a := Z₂.nominal.facetNormal fun j => l.get ⟨j, by omega⟩ with hadef
  have ha' : ∀ i, ((Z₂.step_normalRat l hlen i : ℚ) : ℝ) = a i := aux_normal Z₂ l hlen
  -- the checked inequality, read as reals
  have hreal : |a ⬝ᵥ (fun i => toReal (Z₁.c i) - toReal (Z₂.c i))|
      + ∑ j, |a ⬝ᵥ fun i => toReal (Z₁.G j i)| ≤ ∑ k, |a ⬝ᵥ Z₂.nominal.G k| := by
    have h : (_ : ℝ) ≤ _ := Rat.cast_le.mpr hchk
    push_cast at h
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, ha', ToRat.toReal_toRat] at h
    exact h
  have hmain : |a ⬝ᵥ (p - Z₂.nominal.c)| ≤ ∑ k, |a ⬝ᵥ Z₂.nominal.G k| := by
    refine le_trans ?_ hreal
    have hp2 : p - Z₂.nominal.c = (fun i => toReal (Z₁.c i) - toReal (Z₂.c i))
        + ∑ j, α j • fun i => toReal (Z₁.G j i) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp' i]
      rw [Finset.sum_congr rfl fun j _ => mul_comm (α j) _]
      show _ - toReal (Z₂.c i) = _
      ring
    rw [hp2, dotProduct_add, dotProduct_sum]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)))
    rw [dotProduct_smul, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hα j)
  -- scaled by a number that is not negative
  simp only [smul_dotProduct, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hmain (abs_nonneg _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
