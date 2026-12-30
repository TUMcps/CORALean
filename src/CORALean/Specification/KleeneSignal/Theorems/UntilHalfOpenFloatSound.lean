module

public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpen
public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpenFloat
public import CORALean.Specification.KleeneSignal.Theorems.UntilSpec
public import CORALean.Specification.KleeneSignal.Theorems.UntilFloatSound
public import CORALean.Specification.KleeneSignal.Theorems.AndMapTime
public import CORALean.Specification.KleeneSignal.Theorems.OrMapTime
public import CORALean.Specification.KleeneSignal.Theorems.AtAnd
public import CORALean.Specification.KleeneSignal.Theorems.AtOr
public import CORALean.Specification.STLInterval.Theorems.ContainsZeroSet
public import CORALean.Specification.STLInterval.Theorems.Basic

@[expose] public section

/-!
# The float half-open until is sound

A `True` or `False` of `untilHalfOpenFloat` is that of the exact half-open until of the signals
read as reals, the until of [1, Sec. 4.2 (operators)] with `lhs` asked at `t` too.

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal read as reals is valid
* `hr` – the right signal read as reals is valid

## Conclusion
* the float until is valid, and its `True` and `False` are exact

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

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem KleeneSignal.untilHalfOpenFloat_sound (lhs rhs : KleeneSignal 𝕋)
    (hl : (lhs.mapTime toReal).IsValid) (hr : (rhs.mapTime toReal).IsValid)
    (U : STLInterval 𝕋) : -- --- CONCL ---
    ((lhs.untilHalfOpenFloat U rhs).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      (((lhs.untilHalfOpenFloat U rhs).mapTime toReal).at t = Kleene.tt →
        ((lhs.mapTime toReal).untilHalfOpen U.toRealInterval (rhs.mapTime toReal)).at t =
          Kleene.tt) ∧
      (((lhs.untilHalfOpenFloat U rhs).mapTime toReal).at t = Kleene.ff →
        ((lhs.mapTime toReal).untilHalfOpen U.toRealInterval (rhs.mapTime toReal)).at t =
          Kleene.ff) := by -- --- PROOF ---
  -- the strict untils, float and exact
  obtain ⟨hvf, hf⟩ := KleeneSignal.untilFloat_sound lhs rhs hl hr U
  obtain ⟨hve, -⟩ := KleeneSignal.until_spec _ _ hl hr U.toRealInterval
  set F := (lhs.untilFloat U rhs).mapTime toReal with hF
  set E := (lhs.mapTime toReal).until U.toRealInterval (rhs.mapTime toReal) with hE
  -- the same `&` on both
  have h2 : ∀ a b : KleeneSignal 𝕋, (fun k => (![a, b] k).mapTime toReal) =
      ![a.mapTime toReal, b.mapTime toReal] :=
    fun a b => funext fun j => match j with | 0 => rfl | 1 => rfl
  have hpair : ∀ X : KleeneSignal ℝ, X.IsValid → ∀ k, (![lhs.mapTime toReal, X] k).IsValid := by
    intro X hX k; fin_cases k <;> simpa
  obtain ⟨hvaf, haf⟩ := KleeneSignal.at_and _ (hpair F hvf)
  obtain ⟨hvae, hae⟩ := KleeneSignal.at_and _ (hpair E hve)
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at haf hae
  have hz : U.toRealInterval.containsZero = U.containsZero := by
    rw [Bool.eq_iff_iff, STLInterval.containsZero_iff_mem, STLInterval.containsZero_iff_mem,
      STLInterval.set_toRealInterval]
  -- `&` keeps soundness
  have hand : ∀ t : ℝ, 0 ≤ t →
      ((KleeneSignal.and_ ![lhs.mapTime toReal, F]).at t = Kleene.tt →
        (KleeneSignal.and_ ![lhs.mapTime toReal, E]).at t = Kleene.tt) ∧
      ((KleeneSignal.and_ ![lhs.mapTime toReal, F]).at t = Kleene.ff →
        (KleeneSignal.and_ ![lhs.mapTime toReal, E]).at t = Kleene.ff) := by
    intro t ht
    rw [(haf t ht).1, (haf t ht).2, (hae t ht).1, (hae t ht).2]
    exact ⟨fun h => ⟨h.1, (hf t ht).1 h.2⟩, fun h => h.imp id (hf t ht).2⟩
  unfold KleeneSignal.untilHalfOpenFloat KleeneSignal.untilHalfOpen
  dsimp only
  rw [hz]
  split_ifs
  -- with `0 ∈ U`, `|` of `rhs` on both
  · simp only [KleeneSignal.or_mapTime, h2, KleeneSignal.and_mapTime, ← hF, ← hE]
    have hpair' : ∀ X : KleeneSignal ℝ, X.IsValid → ∀ k, (![X, rhs.mapTime toReal] k).IsValid := by
      intro X hX k; fin_cases k <;> simpa
    obtain ⟨hvof, hof⟩ := KleeneSignal.at_or _ (hpair' _ hvaf)
    obtain ⟨-, hoe⟩ := KleeneSignal.at_or _ (hpair' _ hvae)
    simp only [Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hof hoe
    refine ⟨hvof, fun t ht => ?_⟩
    rw [(hof t ht).1, (hof t ht).2, (hoe t ht).1, (hoe t ht).2]
    exact ⟨fun h => h.imp (hand t ht).1 id, fun h => ⟨(hand t ht).2 h.1, h.2⟩⟩
  · simp only [KleeneSignal.and_mapTime, h2, ← hF, ← hE]
    exact ⟨hvaf, hand⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
