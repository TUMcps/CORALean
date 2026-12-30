module

public import CORALean.Specification.KleeneSignal.Theorems.UntilHalfOpenSpec
public import CORALean.Specification.Kleene.Theorems.Basic

@[expose] public section

/-!
# The half-open until is monotone

Larger operands give a larger until, as the strict one of [1, Sec. 4.2 (operators)], in the order
`False < Unknown < True`.

## Inputs
* `l` – left signal
* `l'` – larger left signal
* `r` – right signal
* `r'` – larger right signal
* `U` – time interval

## Hypotheses
* `hl` – `l` is valid
* `hl'` – `l'` is valid
* `hr` – `r` is valid
* `hr'` – `r'` is valid
* `h1` – `l` lies below `l'`
* `h2` – `r` lies below `r'`

## Conclusion
* the until of `l` and `r` lies below that of `l'` and `r'`

## References

* [1] [F. Lercher and M. Althoff. "Using Four-Valued Signal Temporal Logic for Incremental
      Verification of Hybrid Systems". Computer Aided Verification,
      2024.](../../../../../references/2024/lercher-cav-four-valued-stl.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem KleeneSignal.untilHalfOpen_mono (l l' r r' : KleeneSignal ℝ) (hl : l.IsValid)
    (hl' : l'.IsValid) (hr : r.IsValid) (hr' : r'.IsValid) (U : STLInterval ℝ)
    (h1 : ∀ t : ℝ, 0 ≤ t → l.at t ≤ l'.at t)
    (h2 : ∀ t : ℝ, 0 ≤ t → r.at t ≤ r'.at t) : -- --- CONCL ---
    ∀ t : ℝ, 0 ≤ t → (l.untilHalfOpen U r).at t ≤ (l'.untilHalfOpen U r').at t
    := by -- --- PROOF ---
  intro t ht
  obtain ⟨-, h⟩ := KleeneSignal.untilHalfOpen_spec l r hl hr U
  obtain ⟨-, h'⟩ := KleeneSignal.untilHalfOpen_spec l' r' hl' hr' U
  have hpos : ∀ t', t' - t ∈ U.set → 0 ≤ t' := fun t' hu => by
    have := STLInterval.zero_le_of_mem_set U _ hu; linarith
  rw [Kleene.le_iff_tt_ff]
  refine ⟨fun htt => ?_, fun hff => ?_⟩
  · obtain ⟨t', hu, hr0, hl0⟩ := ((h t ht).1).1 htt
    exact ((h' t ht).1).2 ⟨t', hu, ((Kleene.le_iff_tt_ff _ _).1 (h2 t' (hpos t' hu))).1 hr0,
      fun x hx1 hx2 => ((Kleene.le_iff_tt_ff _ _).1 (h1 x (ht.trans hx1))).1 (hl0 x hx1 hx2)⟩
  · refine ((h t ht).2).2 fun t' hu => ?_
    rcases ((h' t ht).2).1 hff t' hu with hr0 | ⟨x, hx1, hx2, hx3⟩
    · exact Or.inl (((Kleene.le_iff_tt_ff _ _).1 (h2 t' (hpos t' hu))).2 hr0)
    · exact Or.inr ⟨x, hx1, hx2, ((Kleene.le_iff_tt_ff _ _).1 (h1 x (ht.trans hx1))).2 hx3⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
