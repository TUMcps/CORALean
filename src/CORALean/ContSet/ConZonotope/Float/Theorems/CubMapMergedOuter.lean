module

public import CORALean.ContSet.ConZonotope.Float.Operations.CubMapMerged
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.ConZonotope.Float.Theorems.OperandFactors
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingNominal
public import CORALean.ContSet.Zonotope.Float.Theorems.CubMapFactors

@[expose] public section

/-!
# The merged cubic map encloses the image of a constrained zonotope

A point of the set keeps its factors on the linear monomials of the zonotope's map
(`Zonotope.cubMap_factors`), so it satisfies the padded constraints there, and its image is the
map's point at those factors.

## Inputs
* `T` – cubic tensor
* `cZ` – constrained zonotope

## Hypotheses
* none

## Conclusion
* the image of every point lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.cubMapMerged_outer (T : Fin m → Fin n → Mat 𝕋 n n)
    (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.cubEval (fun i k => toRealMat (T i k)) '' cZ.toSet
      ⊆ (cZ.cubMapMerged T).toSet := by -- --- PROOF ---
  rintro _ ⟨_, ⟨z, hz, e, he, rfl⟩, rfl⟩
  obtain ⟨β, hβ, hP, hzβ⟩ := ConZonotope.mem_nominalSet_iff.mp hz
  set Z : Zonotope (Vec 𝕋 n) := ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩ with hZ
  obtain ⟨β', hβ', hle, hext, hpt⟩ := ConZonotope.exists_operand_factors cZ Z hZ β hβ he
  obtain ⟨γ, hγ, hlin, hN, e', he', heq⟩ := Zonotope.cubMap_factors T Z β' hβ'
  -- the padded rows read the first factors, which are `β`
  have hlen : cZ.h ≤ (Z.cubMap T).h := le_trans hle hN
  have hrow : ∀ a : Vec 𝕋 cZ.h, ∑ l : Fin (Z.cubMap T).h,
      toReal (ConZonotope.step_padRow a l) * γ l = ∑ j, toReal (a j) * β j := by
    intro a
    have hsplit : (Z.cubMap T).h = cZ.h + ((Z.cubMap T).h - cZ.h) := by omega
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
    have h2 : ∀ t : Fin ((Z.cubMap T).h - cZ.h),
        toReal (ConZonotope.step_padRow (K := (Z.cubMap T).h) a
          (Fin.cast hsplit.symm (Fin.natAdd cZ.h t))) = 0 := fun t => by
      rw [ConZonotope.step_padRow, dif_neg (by simp), toReal_zero]
    simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : (s : ℕ) < Z.absorbRoundingIfAny.h := lt_of_lt_of_le s.2 hle
    rw [ConZonotope.step_padRow, dif_pos (by simp), hlin _ ⟨s, hs⟩ (by simp),
      hext s ⟨s, hs⟩ rfl]
    simp
  -- the nominal point of the result, and its box
  refine ⟨fun i => toReal ((Z.cubMap T).c i) + ∑ l, toReal ((Z.cubMap T).G l i) * γ l,
    ConZonotope.mem_nominalSet_iff.mpr ⟨γ, hγ, ?_, fun _ => rfl⟩, e', he', ?_⟩
  · refine HPolytope.mem_nominal_iff.mpr ⟨fun i => i.elim0, fun r => ?_⟩
    have h := (HPolytope.mem_nominal_iff.mp hP).2 r
    change |(∑ l : Fin (Z.cubMap T).h, toReal (ConZonotope.step_padRow (cZ.P.Ae r) l) * γ l)
        - toReal (cZ.P.be r)| ≤ |toReal (cZ.P.be_error r)|
    rw [hrow]
    exact h
  · have hx : z + e = fun i => toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j + e i := by
      funext i; simp [hzβ i]
    change _ = Real.PolyZonotope.cubEval (fun i k => toRealMat (T i k)) (z + e)
    rw [hx, hpt, heq]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
