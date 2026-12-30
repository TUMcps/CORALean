module

public import CORALean.Specification.FourValued.Theorems.Basic
public import CORALean.Specification.FourValuedSignal.Definitions.IsValid
public import CORALean.Specification.FourValuedSignal.Operations.UntilHalfOpen
public import CORALean.Specification.FourValuedSignal.Theorems.MinMaxSpec
public import CORALean.Specification.FourValuedSignal.Theorems.ToKleeneSignalAtIff
public import CORALean.Specification.KleeneSignal.Theorems.UntilHalfOpenSpec
public import CORALean.Specification.STLInterval.Theorems.ZeroLeOfMemSet

@[expose] public section

/-!
# The four-valued half-open until

The value at `t` is the join of the half-open Kleene untils of the two refinements, each the
maximum over `t' ∈ t + U` of the minimum of `rhs t'` and `lhs` on `[t, t')`
(`KleeneSignal.untilHalfOpen_spec`). So it is `True` exactly if some `t'` has `rhs` `True` and
`lhs` `True` on `[t, t')`, and `False` exactly if at every `t'` `rhs` is `False` or `lhs` is
`False` somewhere on `[t, t')`. [1, Sec. 4.3 (operators)] asks `lhs` on `(t, t')`.

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal is valid
* `hr` – the right signal is valid

## Conclusion
* the until exists, is valid, and has these values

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

/-- The half-open until is the join of the half-open untils of the two refinements. -/
theorem FourValuedSignal.untilHalfOpen_spec (lhs rhs : FourValuedSignal ℝ) (hl : lhs.IsValid)
    (hr : rhs.IsValid) (U : STLInterval ℝ) : -- --- CONCL ---
    let minU := (lhs.toKleeneSignal Kleene.ff).untilHalfOpen U (rhs.toKleeneSignal Kleene.ff)
    let maxU := (lhs.toKleeneSignal Kleene.tt).untilHalfOpen U (rhs.toKleeneSignal Kleene.tt)
    ∃ r, lhs.untilHalfOpen U rhs = some r ∧ r.IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      r.at t = FourValued.join (minU.at t) (maxU.at t) ∧
      (r.at t = FourValued.ii ↔ minU.at t ≠ maxU.at t) ∧
      (minU.at t = maxU.at t → r.at t = FourValued.fromKleene (minU.at t)) ∧
      (r.at t = FourValued.tt ↔ ∃ t', t' - t ∈ U.set ∧ rhs.at t' = FourValued.tt ∧
        ∀ x, t ≤ x → x < t' → lhs.at x = FourValued.tt) ∧
      (r.at t = FourValued.ff ↔ ∀ t', t' - t ∈ U.set → rhs.at t' = FourValued.ff ∨
        ∃ x, t ≤ x ∧ x < t' ∧ lhs.at x = FourValued.ff) := by -- --- PROOF ---
  intro minU maxU
  -- the refinements are valid, and so are their untils
  obtain ⟨hvm, hm⟩ := KleeneSignal.untilHalfOpen_spec _ _ (lhs.toKleeneSignal_spec hl Kleene.ff).1
    (rhs.toKleeneSignal_spec hr Kleene.ff).1 U
  obtain ⟨hvx, hx⟩ := KleeneSignal.untilHalfOpen_spec _ _ (lhs.toKleeneSignal_spec hl Kleene.tt).1
    (rhs.toKleeneSignal_spec hr Kleene.tt).1 U
  obtain ⟨inc, hinc, hvr, hmm⟩ := FourValuedSignal.minMax_spec _ _ _ hvm hvx rfl
  refine ⟨⟨_, inc⟩, ?_, hvr, fun t ht => ?_⟩
  · unfold FourValuedSignal.untilHalfOpen
    dsimp only
    rw [hinc]
    rfl
  obtain ⟨hr1, hr2⟩ := hmm t ht
  obtain ⟨hmt, hmf⟩ := hm t ht
  obtain ⟨hxt, hxf⟩ := hx t ht
  -- a witness `t'` lies after `t`, so the refinements are read there
  have hpos : ∀ t', t' - t ∈ U.set → 0 ≤ t' := fun t' hu => by
    have := STLInterval.zero_le_of_mem_set U _ hu; linarith
  have hat := fun x (hx0 : 0 ≤ x) => lhs.toKleeneSignal_at_iff hl x hx0
  have hat' := fun x (hx0 : 0 ≤ x) => rhs.toKleeneSignal_at_iff hr x hx0
  -- the four conditions on the refinements, in terms of the four-valued signals
  have e1 : minU.at t =
      Kleene.tt ↔ ∃ t', t' - t ∈ U.set ∧ rhs.at t' = FourValued.tt ∧
        ∀ x, t ≤ x → x < t' → lhs.at x = FourValued.tt :=
    hmt.trans (exists_congr fun t' => and_congr_right fun hu => and_congr
      (hat' t' (hpos t' hu)).1 (forall_congr' fun x => forall_congr' fun h1 =>
        forall_congr' fun h2 => (hat x (by linarith)).1))
  -- the same for the refinement with inconclusive as `True`
  have e3 : maxU.at t =
      Kleene.tt ↔ ∃ t', t' - t ∈ U.set ∧ (rhs.at t' = FourValued.tt ∨ rhs.at t' = FourValued.ii) ∧
        ∀ x, t ≤ x → x < t' → lhs.at x = FourValued.tt ∨ lhs.at x = FourValued.ii :=
    hxt.trans (exists_congr fun t' => and_congr_right fun hu => and_congr
      (hat' t' (hpos t' hu)).2.2.2.1 (forall_congr' fun x => forall_congr' fun h1 =>
        forall_congr' fun h2 => (hat x (by linarith)).2.2.2.1))
  -- and the `False` conditions of the two refinements
  have e2 : minU.at t =
      Kleene.ff ↔ ∀ t', t' - t ∈ U.set → (rhs.at t' = FourValued.ff ∨ rhs.at t' = FourValued.ii) ∨
        ∃ x, t ≤ x ∧ x < t' ∧ (lhs.at x = FourValued.ff ∨ lhs.at x = FourValued.ii) :=
    hmf.trans (forall_congr' fun t' => forall_congr' fun hu => or_congr (hat' t' (hpos t' hu)).2.1
      (exists_congr fun x => and_congr_right fun h1 => and_congr_right fun h2 =>
        (hat x (by linarith)).2.1))
  have e4 : maxU.at t =
      Kleene.ff ↔ ∀ t', t' - t ∈ U.set → rhs.at t' = FourValued.ff ∨
        ∃ x, t ≤ x ∧ x < t' ∧ lhs.at x = FourValued.ff :=
    hxf.trans (forall_congr' fun t' => forall_congr' fun hu => or_congr
      (hat' t' (hpos t' hu)).2.2.2.2.1 (exists_congr fun x => and_congr_right fun h1 =>
        and_congr_right fun h2 => (hat x (by linarith)).2.2.2.2.1))
  -- the common value of the two refinements decides the result
  set a := minU.at t with ha
  set b := maxU.at t with hb
  have hj : (⟨minU, inc⟩ : FourValuedSignal ℝ).at t = FourValued.join a b := by
    unfold FourValued.join
    split_ifs with he
    · exact hr2 he
    · exact hr1.2 he
  refine ⟨hj, hr1, hr2, ?_, ?_⟩
  · -- True: the two refinements agree and are True
    constructor
    · intro h
      have hab : a = b := by
        by_contra hne
        rw [hr1.2 hne] at h
        exact absurd h (by simp)
      rw [hr2 hab] at h
      exact e1.1 ((FourValued.fromKleene_eq_tt_iff a).1 h)
    · intro h
      have hat : a = Kleene.tt := e1.2 h
      have hbt : b = Kleene.tt := e3.2 (by
        obtain ⟨t', hu, hr', hl'⟩ := h
        exact ⟨t', hu, Or.inl hr', fun x h1 h2 => Or.inl (hl' x h1 h2)⟩)
      rw [hr2 (hat.trans hbt.symm), hat]
      rfl
  · -- False: the two refinements agree and are False
    constructor
    · intro h
      have hab : a = b := by
        by_contra hne
        rw [hr1.2 hne] at h
        exact absurd h (by simp)
      rw [hr2 hab] at h
      exact e4.1 (hab ▸ (FourValued.fromKleene_eq_ff_iff a).1 h)
    · intro h
      have hbf : b = Kleene.ff := e4.2 h
      have haf : a = Kleene.ff := e2.2 (fun t' hu => by
        rcases h t' hu with h' | ⟨x, h1, h2, h3⟩
        · exact Or.inl (Or.inl h')
        · exact Or.inr ⟨x, h1, h2, Or.inl h3⟩)
      rw [hr2 (haf.trans hbf.symm), haf]
      rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
