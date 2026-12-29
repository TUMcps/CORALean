module

public import CORALean.Specification.FiniteSignal.Operations.FindIntervals

@[expose] public section

/-!
# The runs of a signal with renamed values

The runs of a signal whose values are mapped by `g` are the runs of the signal for the condition
composed with `g`.

## Inputs
* `T` – time stamps
* `V` – values
* `W` – mapped values
* `g` – map of the values
* `cond` – condition
* `s` – signal

## Hypotheses
* none

## Conclusion
* the two lists of runs are equal
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

/-- The runs of a signal with mapped values are those of the composed condition. -/
theorem FiniteSignal.findIntervals_map {T V W : Type} [Zero T] (g : V → W) (cond : W → Bool)
    (s : FiniteSignal T V) : -- --- CONCL ---
    FiniteSignal.findIntervals (⟨s.time, s.value.map g⟩ : FiniteSignal T W) cond
      = s.findIntervals (fun v => cond (g v)) := by -- --- PROOF ---
  -- the loop reads the values through the condition only
  have hloop : ∀ (L : List (T × V)) (start : T),
      FiniteSignal.step_findIntervalsLoop cond start (L.map (Prod.map id g))
        = FiniteSignal.step_findIntervalsLoop (fun v => cond (g v)) start L := by
    intro L
    induction L with
    | nil => intro; rfl
    | cons x rest ih =>
      intro start
      cases rest with
      | nil => rfl
      | cons y rest =>
        simp only [List.map_cons, FiniteSignal.step_findIntervalsLoop, Prod.map_fst, Prod.map_snd,
          id_eq]
        rw [← ih]
        rfl
  -- the breakpoints carry the mapped values
  have hpairs : FiniteSignal.pairs (⟨s.time, s.value.map g⟩ : FiniteSignal T W)
      = s.pairs.map (Prod.map id g) := by
    simp [FiniteSignal.pairs, List.zip_map_right]
  unfold FiniteSignal.findIntervals
  rw [hpairs, hloop]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
