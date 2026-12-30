module

public import CORALean.Specification.FiniteSignal.Theorems.ToKleeneSignalSpec
public import CORALean.Specification.KleeneSignal.Theorems.AndMapTime
public import CORALean.Specification.KleeneSignal.Theorems.AtAnd
public import CORALean.Specification.KleeneSignal.Theorems.AtOr
public import CORALean.Specification.KleeneSignal.Theorems.Basic
public import CORALean.Specification.KleeneSignal.Theorems.IndicatorSpec
public import CORALean.Specification.KleeneSignal.Theorems.OrMapTime
public import CORALean.Specification.KleeneSignal.Theorems.UntilFloatExactRat
public import CORALean.Specification.KleeneSignal.Theorems.UntilHalfOpenSpec
public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.FormulaHasValidSignals
public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.FormulaHolds
public import CORALean.Specification.STLInterval.Theorems.ZeroLeOfMemSet
public import CORALean.Specification.OnlineReachSetAnalyzer.Operations.EvaluateExact
public import CORALean.Specification.STLInterval.Theorems.Basic
public import CORALean.Specification.STLInterval.Theorems.ToExactToRealInterval

@[expose] public section

/-!
# The evaluated signal has the value of the formula at every time

The semantics of [1, Sec. 2.2] in three values, with the half-open until.

## Inputs
* `φ` – formula with a finite Kleene signal per proposition

## Hypotheses
* `hv` – the signal of every proposition is valid

## Conclusion
* the signal is valid, and at every `t ≥ 0` it is `True` where the formula holds and `False` where
  it is false

## References

* [1] [H. Roehm, J. Oehlerking, T. Heinz and M. Althoff. "STL Model Checking of Continuous and
      Hybrid Systems". Proceedings of the International Symposium on Automated Technology for
      Verification and Analysis,
      2016.](../../../../../references/2016/roehm-atva-stl-model-checking.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The pair of two signals is read pairwise. -/
private theorem aux_pair (a b : KleeneSignal ExactRat) :
    (fun k => (![a, b] k).mapTime toReal) = ![a.mapTime toReal, b.mapTime toReal] :=
  funext fun j => match j with | 0 => rfl | 1 => rfl


-- =======================================  MAIN THEOREM  ======================================= --

/-- The evaluated signal has the value of the formula at every time. -/
theorem OnlineReachSetAnalyzer.Formula.evaluateExact_sound
    (φ : OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene))
    (hv : φ.HasValidSignals) : -- --- CONCL ---
    (φ.evaluateExact.mapTime toReal).IsValid ∧ ∀ (v : Bool) (t : ℝ), 0 ≤ t →
      ((φ.evaluateExact.mapTime toReal).at t = Kleene.fromBool v ↔
        φ.Holds v t) := by -- --- PROOF ---
  -- the value at a time as the two verdicts `True` and `False`
  have two : ∀ (k : Kleene) (P : Bool → Prop), (k = .tt ↔ P true) → (k = .ff ↔ P false) →
      ∀ v, k = Kleene.fromBool v ↔ P v := fun _ _ h1 h2 v => by
    cases v
    exacts [h2, h1]
  -- the constant signals of `tt` and `ff`
  have const : ∀ (k : Kleene),
      ((KleeneSignal.indicator (STLInterval.empty : STLInterval ExactRat) k k).mapTime
        toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((KleeneSignal.indicator (STLInterval.empty : STLInterval ExactRat) k k).mapTime
        toReal).at t = k := by
    intro k
    rw [KleeneSignal.indicator_mapTime]
    have h := KleeneSignal.indicator_spec
      (STLInterval.empty : STLInterval ExactRat).toRealInterval k k
    refine ⟨h.1, fun t ht => ?_⟩
    by_cases hm : t ∈ (STLInterval.empty : STLInterval ExactRat).toRealInterval.set
    exacts [(h.2 t ht).1 hm, (h.2 t ht).2 hm]
  -- node by node: the signal of each operand is valid and has its value
  induction φ with
  | tt =>
    refine ⟨(const .tt).1, fun v t ht => ?_⟩
    rw [OnlineReachSetAnalyzer.Formula.evaluateExact, (const .tt).2 t ht]
    cases v <;> simp [OnlineReachSetAnalyzer.Formula.Holds, Kleene.fromBool]
  | ff =>
    refine ⟨(const .ff).1, fun v t ht => ?_⟩
    rw [OnlineReachSetAnalyzer.Formula.evaluateExact, (const .ff).2 t ht]
    cases v <;> simp [OnlineReachSetAnalyzer.Formula.Holds, Kleene.fromBool]
  -- a proposition: the converted signal of its finite signal, the times read exactly
  | ap l s =>
    have hr : (s.mapTime toExact).mapTime toReal = s.mapTime toReal := by
      simp only [FiniteSignal.mapTime, List.map_map]
      congr 1
      exact List.map_congr_left fun a _ => toReal_toExact a
    have h := FiniteSignal.toKleeneSignal_spec (s.mapTime toExact) (hr ▸ hv)
    refine ⟨h.1, fun v t ht => ?_⟩
    rw [OnlineReachSetAnalyzer.Formula.evaluateExact, h.2 t ht,
      OnlineReachSetAnalyzer.Formula.Holds]
    -- reading the times exactly changes no cell
    have hf : (((s.mapTime toExact).time.zip (s.mapTime toExact).value).find?
          (fun c => decide (t < toReal c.1))).map Prod.snd
        = ((s.time.zip s.value).find? (fun c => decide (t < toReal c.1))).map Prod.snd := by
      have hp : (fun c : ExactRat × Kleene => decide (t < toReal c.1)) ∘ Prod.map toExact id
          = fun c : 𝕋 × Kleene => decide (t < toReal c.1) :=
        funext fun c => by simp [toReal_toExact]
      simp only [FiniteSignal.mapTime, List.zip_map_left, List.find?_map, Option.map_map, hp]
      rfl
    rw [hf]
    rfl
  -- `~` swaps the verdicts
  | not φ ih =>
    have ih := ih hv
    refine ⟨KleeneSignal.not_isValid _ ih.1, fun v t ht => ?_⟩
    change (φ.evaluateExact.mapTime toReal).not.at t = _ ↔ φ.Holds (!v) t
    rw [KleeneSignal.at_not _ ih.1, ← ih.2 (!v) t ht]
    cases (φ.evaluateExact.mapTime toReal).at t <;> cases v <;> simp [Kleene.not, Kleene.fromBool]
  -- `&` and `|`: Kleene's connectives at every time
  | and φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ hv.1
    have ih₂ := ih₂ hv.2
    rw [OnlineReachSetAnalyzer.Formula.evaluateExact, KleeneSignal.and_mapTime, aux_pair]
    obtain ⟨hvalid, hat⟩ := KleeneSignal.at_and
      ![φ.evaluateExact.mapTime toReal, ψ.evaluateExact.mapTime toReal]
      (fun k => by fin_cases k; exacts [ih₁.1, ih₂.1])
    refine ⟨hvalid, fun v t ht => two _ (fun v => (φ.and ψ).Holds v t) ?_ ?_ v⟩
    · rw [(hat t ht).1, Fin.forall_fin_two]
      exact and_congr (ih₁.2 true t ht) (ih₂.2 true t ht)
    · rw [(hat t ht).2, Fin.exists_fin_two]
      exact or_congr (ih₁.2 false t ht) (ih₂.2 false t ht)
  -- the dual: one operand for `True`, both for `False`
  | or φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ hv.1
    have ih₂ := ih₂ hv.2
    rw [OnlineReachSetAnalyzer.Formula.evaluateExact, KleeneSignal.or_mapTime, aux_pair]
    obtain ⟨hvalid, hat⟩ := KleeneSignal.at_or
      ![φ.evaluateExact.mapTime toReal, ψ.evaluateExact.mapTime toReal]
      (fun k => by fin_cases k; exacts [ih₁.1, ih₂.1])
    refine ⟨hvalid, fun v t ht => two _ (fun v => (φ.or ψ).Holds v t) ?_ ?_ v⟩
    · rw [(hat t ht).1, Fin.exists_fin_two]
      exact or_congr (ih₁.2 true t ht) (ih₂.2 true t ht)
    · rw [(hat t ht).2, Fin.forall_fin_two]
      exact and_congr (ih₁.2 false t ht) (ih₂.2 false t ht)
  -- until: the float half-open until is the exact one over the rationals
  | «until» I φ ψ ih₁ ih₂ =>
    have ih₁ := ih₁ hv.1
    have ih₂ := ih₂ hv.2
    set A := φ.evaluateExact with hA
    set B := ψ.evaluateExact with hB
    have hU : I.toExact.toRealInterval = I.toRealInterval := I.toExact_toRealInterval
    -- the strict until is exact over the rationals
    have hF := KleeneSignal.untilFloat_exactRat A B ih₁.1 ih₂.1 I.toExact
    rw [hU] at hF
    have hE := KleeneSignal.until_spec _ _ ih₁.1 ih₂.1 I.toRealInterval
    have hH := KleeneSignal.untilHalfOpen_spec _ _ ih₁.1 ih₂.1 I.toRealInterval
    set F := (A.untilFloat I.toExact B).mapTime toReal with hFdef
    set E := (A.mapTime toReal).until I.toRealInterval (B.mapTime toReal) with hEdef
    -- the float steps and the exact steps agree at every time
    have key : ((A.untilHalfOpenFloat I.toExact B).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
        ((A.untilHalfOpenFloat I.toExact B).mapTime toReal).at t
          = ((A.mapTime toReal).untilHalfOpen I.toRealInterval (B.mapTime toReal)).at t := by
      have hpair : ∀ X : KleeneSignal ℝ, X.IsValid → ∀ k, (![A.mapTime toReal, X] k).IsValid :=
        fun X hX k => by fin_cases k; exacts [ih₁.1, hX]
      obtain ⟨hvF, haF⟩ := KleeneSignal.at_and _ (hpair F hF.1)
      obtain ⟨hvE, haE⟩ := KleeneSignal.at_and _ (hpair E hE.1)
      have hz : I.toExact.containsZero = I.toRealInterval.containsZero := by
        rw [Bool.eq_iff_iff, STLInterval.containsZero_iff_mem, STLInterval.containsZero_iff_mem,
          ← hU, STLInterval.set_toRealInterval]
      -- equal verdicts give equal values
      have same : ∀ a b : Kleene, (a = .tt ↔ b = .tt) → (a = .ff ↔ b = .ff) → a = b :=
        fun a b => by cases a <;> cases b <;> simp
      have hand : ∀ t : ℝ, 0 ≤ t → (KleeneSignal.and_ ![A.mapTime toReal, F]).at t
          = (KleeneSignal.and_ ![A.mapTime toReal, E]).at t := fun t ht => by
        apply same
        · rw [(haF t ht).1, (haE t ht).1]
          simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            hF.2 t ht]
        · rw [(haF t ht).2, (haE t ht).2]
          simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            hF.2 t ht]
      -- the same `&` and `|` on both
      unfold KleeneSignal.untilHalfOpenFloat KleeneSignal.untilHalfOpen
      dsimp only
      rw [hz]
      split_ifs
      -- with `0 ∈ I`, `|` of the right signal; without, the `&` alone
      · simp only [KleeneSignal.or_mapTime, aux_pair, KleeneSignal.and_mapTime, ← hFdef, ← hEdef]
        have hpair' : ∀ X : KleeneSignal ℝ, X.IsValid → ∀ k,
            (![X, B.mapTime toReal] k).IsValid := fun X hX k => by
          fin_cases k; exacts [hX, ih₂.1]
        obtain ⟨hvoF, hoF⟩ := KleeneSignal.at_or _ (hpair' _ hvF)
        obtain ⟨-, hoE⟩ := KleeneSignal.at_or _ (hpair' _ hvE)
        refine ⟨hvoF, fun t ht => ?_⟩
        apply same
        · rw [(hoF t ht).1, (hoE t ht).1]
          simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hand t ht]
        · rw [(hoF t ht).2, (hoE t ht).2]
          simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hand t ht]
      · simp only [KleeneSignal.and_mapTime, aux_pair, ← hFdef, ← hEdef]
        exact ⟨hvF, hand⟩
    refine ⟨key.1, fun v t ht => ?_⟩
    change ((A.untilHalfOpenFloat I.toExact B).mapTime toReal).at t = _ ↔ _
    rw [key.2 t ht]
    -- every witness time, and every time from `t` on, is nonnegative
    have later : ∀ t', t' - t ∈ I.set → 0 ≤ t' := fun t' h => by
      have := STLInterval.zero_le_of_mem_set I _ h
      linarith
    have hset : I.toRealInterval.set = I.set := STLInterval.set_toRealInterval I
    -- the two verdicts, with the operands' signals read by induction
    refine two _ (fun v => (OnlineReachSetAnalyzer.Formula.until I φ ψ).Holds v t) ?_ ?_ v
    · rw [(hH.2 t ht).1, hset, OnlineReachSetAnalyzer.Formula.Holds]
      refine exists_congr fun t' => and_congr_right fun h => and_congr
        (ih₂.2 true t' (later t' h)) (forall_congr' fun x => imp_congr_right fun hx =>
          imp_congr_right fun _ => ih₁.2 true x (ht.trans hx))
    · rw [(hH.2 t ht).2, hset, OnlineReachSetAnalyzer.Formula.Holds]
      refine forall_congr' fun t' => imp_congr_right fun h => or_congr
        (ih₂.2 false t' (later t' h)) (exists_congr fun x => and_congr_right fun hx =>
          and_congr_right fun _ => ih₁.2 false x (ht.trans hx))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
