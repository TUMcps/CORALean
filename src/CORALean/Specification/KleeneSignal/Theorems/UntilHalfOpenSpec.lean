module

public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpen
public import CORALean.Specification.KleeneSignal.Theorems.UntilSpec
public import CORALean.Specification.KleeneSignal.Theorems.AtAnd
public import CORALean.Specification.KleeneSignal.Theorems.AtOr
public import CORALean.Specification.STLInterval.Theorems.ContainsZeroSet

@[expose] public section

/-!
# The half-open until of valid three-valued signals

The until is true at `t` exactly if `rhs` is true at some `t' ∈ t + U` and `lhs` on `[t, t')`, and
false exactly if at every such `t'` `rhs` is false or `lhs` is false somewhere on `[t, t')`: the
value is the maximum over `t'` of the minimum of `rhs t'` and `lhs` on `[t, t')` ([1, Sec. 4.2
(operators)] asks `lhs` on `(t, t')`).

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal is valid
* `hr` – the right signal is valid

## Conclusion
* the until is valid with these values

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

theorem KleeneSignal.untilHalfOpen_spec (lhs rhs : KleeneSignal ℝ) (hl : lhs.IsValid)
    (hr : rhs.IsValid) (U : STLInterval ℝ) : -- --- CONCL ---
    (lhs.untilHalfOpen U rhs).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((lhs.untilHalfOpen U rhs).at t = Kleene.tt ↔ ∃ t', t' - t ∈ U.set ∧ rhs.at t' = Kleene.tt ∧
        ∀ x, t ≤ x → x < t' → lhs.at x = Kleene.tt) ∧
      ((lhs.untilHalfOpen U rhs).at t = Kleene.ff ↔ ∀ t', t' - t ∈ U.set → rhs.at t' = Kleene.ff ∨
        ∃ x, t ≤ x ∧ x < t' ∧ lhs.at x = Kleene.ff) := by -- --- PROOF ---
  obtain ⟨hvu, hu⟩ := KleeneSignal.until_spec lhs rhs hl hr U
  have hpair : ∀ k, (![lhs, lhs.until U rhs] k).IsValid := by
    intro k; fin_cases k <;> simpa
  obtain ⟨hva, ha⟩ := KleeneSignal.at_and ![lhs, lhs.until U rhs] hpair
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ha
  have hge : ∀ t t', t' - t ∈ U.set → t ≤ t' := fun t t' h => by
    have := STLInterval.zero_le_of_mem_set U _ h; linarith
  -- the zero test is `0 ∈ U`; then the values of `&` and, for `0 ∈ U`, of `|`
  have h0 := STLInterval.containsZero_iff_mem U
  unfold KleeneSignal.untilHalfOpen
  dsimp only
  split_ifs with hz
  · have hz' : (0 : ℝ) ∈ U.set := h0.1 hz
    have hpair' : ∀ k, (![KleeneSignal.and_ ![lhs, lhs.until U rhs], rhs] k).IsValid := by
      intro k; fin_cases k <;> simpa
    obtain ⟨hvo, ho⟩ := KleeneSignal.at_or _ hpair'
    simp only [Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ho
    refine ⟨hvo, fun t ht => ?_⟩
    have hself : t - t ∈ U.set := by simpa using hz'
    -- `True`: a witness `t' > t` with `lhs` at `t`, or `t' = t`
    rw [(ho t ht).1, (ho t ht).2, (ha t ht).1, (ha t ht).2, (hu t ht).1, (hu t ht).2]
    constructor
    · constructor
      · rintro (⟨h1, t', h2, h3, h4⟩ | h)
        · refine ⟨t', h2, h3, fun x hx1 hx2 => ?_⟩
          rcases hx1.eq_or_lt with rfl | hx1
          · exact h1
          · exact h4 x hx1 hx2
        · exact ⟨t, hself, h, fun x hx1 hx2 => absurd (hx1.trans_lt hx2) (lt_irrefl _)⟩
      · rintro ⟨t', h1, h2, h3⟩
        rcases (hge t t' h1).eq_or_lt with rfl | hlt
        · exact Or.inr h2
        · exact Or.inl ⟨h3 t le_rfl hlt, t', h1, h2, fun x hx1 hx2 => h3 x hx1.le hx2⟩
    -- `False`: every witness fails, at `t' = t` by `rhs t`
    · constructor
      · rintro ⟨h1, h2⟩ t' hu'
        rcases (hge t t' hu').eq_or_lt with rfl | hlt
        · exact Or.inl h2
        · rcases h1 with h1 | h1
          · exact Or.inr ⟨t, le_rfl, hlt, h1⟩
          · rcases h1 t' hu' with h | ⟨x, hx1, hx2, hx3⟩
            · exact Or.inl h
            · exact Or.inr ⟨x, hx1.le, hx2, hx3⟩
      · intro h
        -- `lhs` is `False` at `t`, or every strict witness fails later
        refine ⟨?_, ?_⟩
        · by_cases hlt' : lhs.at t = Kleene.ff
          · exact Or.inl hlt'
          refine Or.inr fun t' hu' => ?_
          rcases h t' hu' with h | ⟨x, hx1, hx2, hx3⟩
          · exact Or.inl h
          · rcases hx1.eq_or_lt with rfl | hx1
            · exact absurd hx3 hlt'
            · exact Or.inr ⟨x, hx1, hx2, hx3⟩
        · rcases h t hself with h | ⟨x, hx1, hx2, -⟩
          · exact h
          · exact absurd (hx1.trans_lt hx2) (lt_irrefl _)
  -- without `0` every witness lies after `t`
  · have hz' : (0 : ℝ) ∉ U.set := fun h => hz (h0.2 h)
    have hlt : ∀ t t', t' - t ∈ U.set → t < t' := fun t t' h => by
      rcases (hge t t' h).eq_or_lt with rfl | h'
      · exact absurd (by simpa using h) hz'
      · exact h'
    refine ⟨hva, fun t ht => ?_⟩
    -- `True`: `lhs` at `t` and a strict witness
    rw [(ha t ht).1, (ha t ht).2, (hu t ht).1, (hu t ht).2]
    constructor
    · constructor
      · rintro ⟨h1, t', h2, h3, h4⟩
        refine ⟨t', h2, h3, fun x hx1 hx2 => ?_⟩
        rcases hx1.eq_or_lt with rfl | hx1
        · exact h1
        · exact h4 x hx1 hx2
      · rintro ⟨t', h1, h2, h3⟩
        exact ⟨h3 t le_rfl (hlt t t' h1), t', h1, h2, fun x hx1 hx2 => h3 x hx1.le hx2⟩
    -- `False`: `lhs` at `t`, or every strict witness fails
    · constructor
      · rintro h1 t' hu'
        rcases h1 with h1 | h1
        · exact Or.inr ⟨t, le_rfl, hlt t t' hu', h1⟩
        · rcases h1 t' hu' with h | ⟨x, hx1, hx2, hx3⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, hx1.le, hx2, hx3⟩
      · intro h
        by_cases hlt' : lhs.at t = Kleene.ff
        · exact Or.inl hlt'
        refine Or.inr fun t' hu' => ?_
        rcases h t' hu' with h | ⟨x, hx1, hx2, hx3⟩
        · exact Or.inl h
        · rcases hx1.eq_or_lt with rfl | hx1
          · exact absurd hx3 hlt'
          · exact Or.inr ⟨x, hx1, hx2, hx3⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
