module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The listed pairs are the pairs `i < j`, each once

## Inputs
* `h` – number of generators

## Hypotheses
* none

## Conclusion
* the list has no repetition and holds exactly the ordered pairs
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.orderedPairs_nodup_mem (h : ℕ) : -- --- CONCL ---
    (MatExp.orderedPairs h).Nodup ∧ ∀ p : Fin h × Fin h,
      p ∈ MatExp.orderedPairs h ↔
        p ∈ Finset.univ.filter (fun p : Fin h × Fin h => p.1 < p.2) := by -- --- PROOF ---
  constructor
  · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_finRange h).filter _).map fun a b hab => (Prod.mk.inj hab).2
    -- different rows have different first entries
    · refine (List.nodup_finRange h).imp fun {i j} hij p hi hj => hij ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hi
      obtain ⟨_, _, hp⟩ := List.mem_map.1 hj
      exact (Prod.mk.inj hp).1.symm
  · intro p
    simp only [MatExp.orderedPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq]
    exact ⟨fun ⟨i, j, hij, hp⟩ => hp ▸ hij, fun hp => ⟨p.1, p.2, hp, rfl⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
