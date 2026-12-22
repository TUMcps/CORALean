module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriCoeff
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingIfAnyNominal
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# `Zonotope.quadMapTri` over-approximates the quadratic map, over a floating-point scalar

The operand is the set itself if its box is zero, else with the box made into generators
(`absorbRoundingIfAny_nominal`); a point of `Z` is a point of the operand (`quadMapTri_coeff`).

## Inputs
* `Q` – quadratic form per output coordinate
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* the quadratic image of `Z` is contained in the computed zonotope
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.5, Claude Opus 5.6
-- Written:       12-November-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The place found by the walk is the entry's row and column. -/
private theorem Zonotope.aux_quadMapTriPlace_eq (N : ℕ)
    (u : Fin (Zonotope.step_quadMapTriPairs N)) : -- --- CONCL ---
    Zonotope.step_quadMapTriPlace N u =
      (Zonotope.step_quadMapTriRow N u, Zonotope.step_quadMapTriCol N u) := by -- --- PROOF ---
  unfold Zonotope.step_quadMapTriPlace
  dsimp only
  split_ifs with h
  · -- the checked pair is the preimage of `u`
    have hs : finSigmaFinEquiv (n := fun j : Fin N => N - j.val)
        ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩⟩ = u := Fin.ext (by rw [finSigmaFinEquiv_apply]; exact h.2.2)
    have hs' := (Equiv.symm_apply_eq finSigmaFinEquiv).mpr hs.symm
    have key : ∀ s, finSigmaFinEquiv.symm u = s →
        (Zonotope.step_quadMapTriRow N u).val = s.1.val + 1 + s.2.val ∧
          (Zonotope.step_quadMapTriCol N u).val = s.1.val := by
      rintro _ rfl
      exact ⟨rfl, rfl⟩
    exact Prod.ext (Fin.ext (key _ hs').1.symm) (Fin.ext (key _ hs').2.symm)
  · rfl

omit [SoundFloatArithmetic 𝕋] in
/-- The stored tables hold what they tabulate. -/
private theorem Zonotope.aux_quadMapTriStored_eq (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope.step_quadMapTriStored Q Z = Zonotope.step_quadMapTriCore Q Z := by
  simp only [Zonotope.step_quadMapTriStored, Vector.getElem_ofFn, Fin.eta, Interval.materialise_eq,
    Zonotope.aux_quadMapTriPlace_eq]
  rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- `{xᵀQ⁽ⁱ⁾x | x ∈ Z} ⊆ Z.quadMapTri Q`. -/
theorem Zonotope.quadMapTri_outer (Q : Fin m → Mat 𝕋 n n)
    (Z : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) '' Z.toSet
      ⊆ (Z.quadMapTri Q).toSet := by -- --- PROOF ---
  rintro _ ⟨x, hx, rfl⟩
  -- the point as a combination of the operand's generators, its image in the stored result
  obtain ⟨β, hβ, hxβ⟩ := Zonotope.mem_nominalSet_iff.mp (Zonotope.absorbRoundingIfAny_nominal Z hx)
  obtain ⟨γ, hγ, e, he, heq⟩ :=
    Zonotope.quadMapTri_coeff Q Z.absorbRoundingIfAny _
      (Zonotope.aux_quadMapTriStored_eq Q _) β hβ
  refine ⟨_, Zonotope.mem_nominalSet_iff.mpr ⟨γ, hγ, fun _ => rfl⟩, e, he, ?_⟩
  have hx' : x = toRealVec Z.absorbRoundingIfAny.c
      + ∑ j, β j • toRealVec (Z.absorbRoundingIfAny.G j) := by
    funext i
    simp [hxβ i, Finset.sum_apply, mul_comm, toRealVec]
  rw [hx', heq]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
