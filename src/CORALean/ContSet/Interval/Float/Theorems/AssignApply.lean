module

public import CORALean.ContSet.Interval.Float.Operations.Assign

@[expose] public section

/-!
# The entries of `Interval.assign`

## Inputs
* `idx` – the entries replaced
* `I` – interval
* `V` – the new values

## Hypotheses
* `h` – `idx` is injective

## Conclusion
* entry `idx k` of the result is entry `k` of the values, every entry that no index names is that
  of the argument
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {α : Type} {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The first index that names `idx k` is `k`. -/
private theorem aux_find (idx : Fin m → Fin n) (h : Function.Injective idx)
    (k : Fin m) : -- --- CONCL ---
    (List.finRange m).find? (fun l => idx l = idx k)
      = some k := by -- --- PROOF ---
  -- some index names `idx k`, and by injectivity it is `k`
  have hs : ((List.finRange m).find? (fun l => idx l = idx k)).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, List.mem_finRange k, by simp⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hl
  rw [hl, h (of_decide_eq_true this)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.assign_apply (idx : Fin m → Fin n) (h : Function.Injective idx)
    (I : Interval (Fin n → α)) (V : Interval (Fin m → α)) : -- --- CONCL ---
    (∀ k, (I.assign idx V).inf (idx k) = V.inf k ∧ (I.assign idx V).sup (idx k) = V.sup k) ∧
      ∀ i, (∀ k, idx k ≠ i) →
        (I.assign idx V).inf i = I.inf i ∧ (I.assign idx V).sup i = I.sup i := by -- --- PROOF ---
  -- the entries that an index names
  refine ⟨fun k => ?_, fun i hi => ?_⟩
  · simp only [Interval.assign, aux_find idx h k, and_self]
  -- the entries that none names
  · have hf : (List.finRange m).find? (fun k => idx k = i) = none := by
      rw [List.find?_eq_none]
      exact fun k _ => by simpa using hi k
    simp only [Interval.assign, hf]
    exact ⟨trivial, trivial⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
