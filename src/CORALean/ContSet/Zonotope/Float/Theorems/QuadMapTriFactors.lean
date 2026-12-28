module

public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriCoeff
public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriStoredEq
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# The factors at which `Zonotope.quadMapTri` holds the image of a point

The image of the point of factors `β` of the operand (its box made into generators,
`absorbRoundingIfAny`) is a point of the result, and the linear terms' factors, the columns
`N, …, 2N - 1` for `N` operand factors, are `β` again. A constrained operand reads its constraints
off them.

## Inputs
* `Q` – quadratic form per output coordinate
* `Z` – zonotope
* `β` – factors of the operand

## Hypotheses
* `hβ` – `β` lies in the unit cube

## Conclusion
* the image is in the result at factors that hold `β` on the linear terms
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The first `N` entries of the lower triangle by columns are its first column. -/
private theorem aux_firstColumn (N : ℕ) (s : Fin N)
    (hs : (s : ℕ) < Zonotope.step_quadMapTriPairs N) : -- --- CONCL ---
    Zonotope.step_quadMapTriRow N ⟨s, hs⟩ = s.succ
      ∧ Zonotope.step_quadMapTriCol N ⟨s, hs⟩ = 0 := by -- --- PROOF ---
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) s.2
  have h : finSigmaFinEquiv (n := fun j : Fin N => N - j.val) ⟨⟨0, hN⟩, ⟨s, by simp⟩⟩
      = ⟨s, hs⟩ := Fin.ext (by rw [finSigmaFinEquiv_apply]; simp)
  have key : ∀ x, finSigmaFinEquiv.symm (⟨s, hs⟩ : Fin (Zonotope.step_quadMapTriPairs N)) = x →
      (Zonotope.step_quadMapTriRow N ⟨s, hs⟩).val = x.1.val + 1 + x.2.val
        ∧ (Zonotope.step_quadMapTriCol N ⟨s, hs⟩).val = x.1.val := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  have k := key _ ((Equiv.symm_apply_eq finSigmaFinEquiv).mpr h.symm)
  exact ⟨Fin.ext (by rw [k.1]; simp [Nat.add_comm]), Fin.ext (by rw [k.2]; rfl)⟩

/-- The first column has `N` entries. -/
private theorem aux_le_pairs (N : ℕ) : -- --- CONCL ---
    N ≤ Zonotope.step_quadMapTriPairs N := by -- --- PROOF ---
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · omega
  · have h1 := Finset.single_le_sum (f := fun j : Fin N => N - j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h0⟩)
    simpa using h1


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.quadMapTri_factors (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n))
    (β : Fin Z.absorbRoundingIfAny.h → ℝ) (hβ : ∀ j, |β j| ≤ 1) : -- --- CONCL ---
    ∃ γ : Fin (Z.quadMapTri Q).h → ℝ, (∀ l, |γ l| ≤ 1)
      ∧ (∀ (l : Fin (Z.quadMapTri Q).h) (s : Fin Z.absorbRoundingIfAny.h),
          (l : ℕ) = Z.absorbRoundingIfAny.h + s → γ l = β s)
      ∧ ∃ e ∈ (Z.quadMapTri Q).I_error.toSet,
        Real.PolyZonotope.quadEval (fun k => toRealMat (Q k))
            (toRealVec Z.absorbRoundingIfAny.c
              + ∑ j, β j • toRealVec (Z.absorbRoundingIfAny.G j))
          = fun i => toReal ((Z.quadMapTri Q).c i)
              + ∑ l, toReal ((Z.quadMapTri Q).G l i) * γ l + e i := by -- --- PROOF ---
  obtain ⟨hγ, e, he, heq⟩ := Zonotope.quadMapTri_coeff Q Z.absorbRoundingIfAny β hβ
  rw [Zonotope.quadMapTri, Zonotope.quadMapTriStored_eq]
  refine ⟨_, hγ, fun l s hl => ?_, e, he, heq⟩
  -- the linear term of factor `s` is entry `s` of the lower triangle
  have hs : (s : ℕ) < Zonotope.step_quadMapTriPairs Z.absorbRoundingIfAny.h :=
    lt_of_lt_of_le s.2 (aux_le_pairs _)
  have hu : l = Fin.natAdd Z.absorbRoundingIfAny.h
      (⟨s, hs⟩ : Fin (Zonotope.step_quadMapTriPairs Z.absorbRoundingIfAny.h)) := Fin.ext hl
  obtain ⟨hr, hc⟩ := aux_firstColumn _ s hs
  rw [hu]
  refine (Fin.append_right (fun t => 2 * β t ^ 2 - 1) _ _).trans ?_
  rw [hr, hc]
  simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
