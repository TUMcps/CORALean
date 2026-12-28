module

public import CORALean.ContSet.ConZonotope.Float.Theorems.MemNominalSet
public import CORALean.ContSet.HPolytope.Float.Theorems.MemNominalIff
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbRoundingIfAny
public import CORALean.ContSet.Zonotope.Float.Theorems.AbsorbRoundingNominal

@[expose] public section

/-!
# The factors of a point of a constrained zonotope in an operation's operand

A set operation computes on `absorbRoundingIfAny`, which makes the box into further generators.
A point of the set is a point of that operand at factors whose first ones are its own, so the
constraints read the same values off them.

## Inputs
* `cZ` – constrained zonotope
* `Z` – its zonotope part
* `β` – factors of the point
* `e` – error point

## Hypotheses
* `hZ` – `Z` is the zonotope part of `cZ`
* `hβ` – `β` lies in the unit cube
* `he` – `e` lies in the box

## Conclusion
* the point has factors in the operand that extend `β`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ConZonotope.exists_operand_factors (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) (Z : Zonotope (Vec 𝕋 n))
    (hZ : Z = ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩) (β : Fin cZ.h → ℝ) (hβ : ∀ j, |β j| ≤ 1)
    {e : Vec ℝ n} (he : e ∈ cZ.I_error.toSet) : -- --- CONCL ---
    ∃ β' : Fin Z.absorbRoundingIfAny.h → ℝ, (∀ j, |β' j| ≤ 1)
      ∧ cZ.h ≤ Z.absorbRoundingIfAny.h
      ∧ (∀ (s : Fin cZ.h) (t : Fin Z.absorbRoundingIfAny.h), (t : ℕ) = s → β' t = β s)
      ∧ (fun i => toReal (cZ.c i) + ∑ j, toReal (cZ.G j i) * β j + e i)
        = toRealVec Z.absorbRoundingIfAny.c
          + ∑ j, β' j • toRealVec (Z.absorbRoundingIfAny.G j) := by -- --- PROOF ---
  subst hZ
  -- the operand is the set itself, its box zero, or the set with the box absorbed
  have hcase : (Zonotope.absorbRoundingIfAny ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩
        = ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩ ∧ e = 0)
      ∨ Zonotope.absorbRoundingIfAny ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩
        = Zonotope.absorbRounding ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩ := by
    unfold Zonotope.absorbRoundingIfAny
    split_ifs with h
    · refine Or.inl ⟨rfl, funext fun i => ?_⟩
      have h1 := toReal_le_of_le (decide_eq_true_iff.mp h i).1
      have h2 := toReal_le_of_le (decide_eq_true_iff.mp h i).2
      rw [toReal_zero] at h1 h2
      exact le_antisymm (le_trans (he i).2 h1) (le_trans h2 (he i).1)
    · exact Or.inr rfl
  generalize Zonotope.absorbRoundingIfAny ⟨cZ.h, cZ.c, cZ.G, cZ.I_error⟩ = W at hcase ⊢
  rcases hcase with ⟨rfl, h0⟩ | rfl
  -- a zero box adds nothing
  · refine ⟨β, hβ, le_refl _, fun s t ht => congrArg β (Fin.ext ht), ?_⟩
    funext i
    simp [h0, Finset.sum_apply, mul_comm, toRealVec]
  -- else one generator per coordinate takes the box
  · have hbound : ∀ i, |e i| ≤ toReal (PolyZonotope.errorBound cZ.I_error i) :=
      fun i => PolyZonotope.abs_le_errorBound he i
    refine ⟨Fin.append β fun i => Real.Zonotope.coefficient
        (toReal (PolyZonotope.errorBound cZ.I_error i)) (e i), ?_, Nat.le_add_right _ _,
      fun s t ht => ?_, ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun j => ?_)
      · exact (Fin.append_left β _ k).symm ▸ hβ k
      · refine (Fin.append_right β _ j).symm ▸ ?_
        exact Real.Zonotope.abs_coefficient_le_one
          ((abs_nonneg _).trans (hbound j)) (hbound j)
    · have h' : t = Fin.castAdd n s := Fin.ext ht
      exact h' ▸ Fin.append_left β _ s
    -- the box's generators give back the error point
    · funext i
      have hbox : ∑ j, toReal (diagonalBlock (PolyZonotope.errorBound cZ.I_error) j i)
          * Real.Zonotope.coefficient (toReal (PolyZonotope.errorBound cZ.I_error j)) (e j)
          = e i := by
        simp only [toReal_diagonalBlock, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, toRealVec]
        exact Real.Zonotope.mul_coefficient (abs_le.mpr (abs_le.mp (hbound i)))
      -- the old generators and the box's, summed apart
      change _ = toReal (cZ.c i) + (∑ j : Fin (cZ.h + n), (Fin.append β
          (fun i => Real.Zonotope.coefficient (toReal (PolyZonotope.errorBound cZ.I_error i))
            (e i)) j • toRealVec (Fin.append cZ.G (diagonalBlock
            (PolyZonotope.errorBound cZ.I_error)) j))) i
      rw [Finset.sum_apply, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, toRealVec,
        mul_comm (β _)]
      rw [← hbox]
      simp only [mul_comm, add_assoc]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
