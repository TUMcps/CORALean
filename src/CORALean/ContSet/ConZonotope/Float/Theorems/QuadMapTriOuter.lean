module

public import CORALean.ContSet.ConZonotope.Float.Operations.QuadMapTri
public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriFactors
public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriLength
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingNominal
public import CORALean.ContSet.ConZonotope.Float.Theorems.OperandFactors

@[expose] public section

/-!
# `ConZonotope.quadMapTri` over-approximates the quadratic map

The point of factors `β` is the point of the zonotope's map at the coefficients of
`quadMapTri_factors`; those of the linear terms, the first column of the triangle, are `β` again, so
the constraints hold on them.

## Inputs
* `Q` – quadratic form per output coordinate
* `cZ` – constrained zonotope

## Hypotheses
* none

## Conclusion
* the quadratic image of `cZ` is contained in the computed set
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

theorem ConZonotope.quadMapTri_outer (Q : Fin m → Mat 𝕋 n n)
    (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) '' cZ.toSet
      ⊆ (cZ.quadMapTri Q).toSet := by -- --- PROOF ---
  rintro _ ⟨_, ⟨z, hz, e, he, rfl⟩, rfl⟩
  obtain ⟨β, hβ, hP, hzβ⟩ := ConZonotope.mem_nominalSet_iff.mp hz
  set Z : Zonotope (Vec 𝕋 n) := ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩ with hZ
  obtain ⟨β', hβ', hle, hext, hpt⟩ := ConZonotope.exists_operand_factors cZ Z hZ β hβ he
  obtain ⟨γ, hγ, hlin, e', he', heq⟩ := Zonotope.quadMapTri_factors Q Z β' hβ'
  set N := Z.absorbRoundingIfAny.h with hN
  -- the constraints read the linear terms of the first factors, whose coefficients are `β`
  have hlen : N + N ≤ (Z.quadMapTri Q).h := by
    rw [hN]; exact Zonotope.quadMapTri_length Q Z
  have hrow : ∀ a : Vec 𝕋 cZ.h, ∑ l : Fin (Z.quadMapTri Q).h,
      toReal (ConZonotope.step_quadRow N a l) * γ l = ∑ j, toReal (a j) * β j := by
    intro a
    have hsplit : (Z.quadMapTri Q).h = N + (cZ.h + ((Z.quadMapTri Q).h - N - cZ.h)) := by omega
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add, Fin.sum_univ_add]
    have h1 : ∀ s : Fin N, toReal (ConZonotope.step_quadRow (K := (Z.quadMapTri Q).h) N a
        (Fin.cast hsplit.symm (Fin.castAdd _ s))) = 0 := fun s => by
      rw [ConZonotope.step_quadRow, dif_neg (by simp), toReal_zero]
    have h2 : ∀ t : Fin ((Z.quadMapTri Q).h - N - cZ.h),
        toReal (ConZonotope.step_quadRow (K := (Z.quadMapTri Q).h) N a
          (Fin.cast hsplit.symm (Fin.natAdd N (Fin.natAdd cZ.h t)))) = 0 := fun t => by
      rw [ConZonotope.step_quadRow, dif_neg (by simp), toReal_zero]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : (s : ℕ) < N := lt_of_lt_of_le s.2 hle
    rw [ConZonotope.step_quadRow, dif_pos (by simp), hlin _ ⟨s, hs⟩ (by simp [hN]),
      hext s ⟨s, hs⟩ rfl]
    simp
  -- the nominal point of the result, and its box
  refine ⟨fun i => toReal ((Z.quadMapTri Q).c i)
      + ∑ l, toReal ((Z.quadMapTri Q).G l i) * γ l,
    ConZonotope.mem_nominalSet_iff.mpr ⟨γ, hγ, ?_, fun _ => rfl⟩, e', he', ?_⟩
  · refine HPolytope.mem_nominal_iff.mpr ⟨fun i => i.elim0, fun r => ?_⟩
    have h := (HPolytope.mem_nominal_iff.mp hP).2 r
    change |(∑ l : Fin (Z.quadMapTri Q).h, toReal (ConZonotope.step_quadRow N (cZ.P.Ae r) l)
        * γ l) - toReal (cZ.P.be r)| ≤ |toReal (cZ.P.be_error r)|
    rw [hrow]
    exact h
  · have hx : z + e = fun i => toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j + e i := by
      funext i; simp [hzβ i]
    change _ = Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) (z + e)
    rw [hx, hpt, heq]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
