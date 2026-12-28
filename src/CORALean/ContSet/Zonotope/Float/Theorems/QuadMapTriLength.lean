module

public import CORALean.ContSet.Zonotope.Float.Theorems.QuadMapTriStoredEq

@[expose] public section

/-!
# `Zonotope.quadMapTri` has at least twice the operand's generators

The squares and the linear terms: `N + N(N + 1)/2 ≥ 2N` for `N` factors.

## Inputs
* `Q` – quadratic form per output coordinate
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* twice the operand's generator count is at most the result's
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.quadMapTri_length (Q : Fin m → Mat 𝕋 n n)
    (Z : Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    Z.absorbRoundingIfAny.h + Z.absorbRoundingIfAny.h ≤ (Z.quadMapTri Q).h := by -- --- PROOF ---
  rw [Zonotope.quadMapTri, Zonotope.quadMapTriStored_eq]
  change _ ≤ Z.absorbRoundingIfAny.h
    + Zonotope.step_quadMapTriPairs Z.absorbRoundingIfAny.h
  refine Nat.add_le_add_left ?_ _
  rcases Nat.eq_zero_or_pos Z.absorbRoundingIfAny.h with h0 | h0
  · omega
  · -- the first column alone has that many entries
    have h1 := Finset.single_le_sum
      (f := fun j : Fin Z.absorbRoundingIfAny.h => Z.absorbRoundingIfAny.h - j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h0⟩)
    simpa using h1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
