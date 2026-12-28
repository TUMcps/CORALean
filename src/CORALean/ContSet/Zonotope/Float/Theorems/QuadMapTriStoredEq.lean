module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.QuadMapTri
public import CORALean.ContSet.Zonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# The stored tables of `quadMapTri` hold what they tabulate

## Inputs
* `Q` – quadratic form per output coordinate
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* the stored form is the plain one
-/

-- Authors:       Claude Sonnet 5.5, Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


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


-- =======================================  MAIN THEOREM  ======================================= --

/-- The stored tables hold what they tabulate. -/
theorem Zonotope.quadMapTriStored_eq (Q : Fin m → Mat 𝕋 n n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope.step_quadMapTriStored Q Z = Zonotope.step_quadMapTriCore Q Z := by
  simp only [Zonotope.step_quadMapTriStored, Vector.getElem_ofFn, Fin.eta, Interval.materialise_eq,
    Zonotope.aux_quadMapTriPlace_eq]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
