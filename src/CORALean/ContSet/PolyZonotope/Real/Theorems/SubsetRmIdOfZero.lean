module

public import CORALean.ContSet.PolyZonotope.Real.Theorems.RmIdToSet

@[expose] public section

/-!
# Factors that no generator reads can be removed

`rmId` pins the removed factors at `1`; where their exponent rows are zero no monomial depends on
them, so every point stays.

## Inputs
* `pZ` – polynomial zonotope
* `S` – factors to remove

## Hypotheses
* `hS` – no generator reads the factors

## Conclusion
* the set lies in the one without the factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {α : Type} [AddCommGroup α] [Module ℝ α]


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.subset_rmId_of_zero (pZ : PolyZonotope α) (S : Finset (Fin pZ.p))
    (hS : ∀ k ∈ S, ∀ i, pZ.E k i = 0) : -- --- CONCL ---
    pZ.toSet ⊆ (pZ.rmId S).toSet := by -- --- PROOF ---
  rw [PolyZonotope.rmId_toSet]
  rintro _ ⟨a, β, ha, hβ, rfl⟩
  -- the factors in `S` set to `1`, which no monomial reads
  refine ⟨fun k => if k ∈ S then 1 else a k, β, fun k => ?_, fun k hk => if_pos hk, hβ, ?_⟩
  · dsimp only
    split
    · simp
    · exact ha k
  refine congrArg (· + ∑ j, β j • pZ.GI j) ?_
  refine congrArg (pZ.c + ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (· • pZ.G i) (Finset.prod_congr rfl fun k _ => ?_)
  by_cases hk : k ∈ S
  · simp [hS k hk]
  · simp [hk]

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
