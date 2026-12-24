module

public import CORALean.Specification.FourValuedSignal.Operations.UntilExact
public import CORALean.Specification.FourValuedSignal.Theorems.MapTimeToExact
public import CORALean.Specification.FourValuedSignal.Theorems.UntilFloatSound
public import CORALean.Specification.KleeneSignal.Theorems.UntilFloatExactRat
public import CORALean.Specification.STLInterval.Theorems.ToExactToRealInterval

@[expose] public section

/-!
# `FourValuedSignal.untilExact` is the until over the reals

The Kleene untils of the two refinements are exact (`KleeneSignal.untilFloat_exactRat`). The result
is inconclusive where they differ and their common value elsewhere, as over the reals; neither
throws.

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal read as reals is valid
* `hr` – the right signal read as reals is valid

## Conclusion
* both untils exist, and the exact one is valid and equal at every time from 0 on
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem FourValuedSignal.untilExact_exact (lhs rhs : FourValuedSignal 𝕋)
    (hl : (lhs.mapTime toReal).IsValid) (hr : (rhs.mapTime toReal).IsValid)
    (U : STLInterval 𝕋) : -- --- CONCL ---
    ∃ r e, lhs.untilExact U rhs = some r ∧
      (lhs.mapTime toReal).until U.toRealInterval (rhs.mapTime toReal) = some e ∧
      (r.mapTime toReal).IsValid ∧
      ∀ t : ℝ, 0 ≤ t → (r.mapTime toReal).at t = e.at t := by -- --- PROOF ---
  rw [← lhs.mapTime_toExact] at hl ⊢
  rw [← rhs.mapTime_toExact] at hr ⊢
  rw [← U.toExact_toRealInterval]
  unfold FourValuedSignal.untilExact
  generalize lhs.mapTime toExact = L at hl ⊢
  generalize rhs.mapTime toExact = R at hr ⊢
  generalize U.toExact = I
  -- the Kleene untils of the refinements, valid and exact
  have hK := fun v => KleeneSignal.untilFloat_exactRat (L.toKleeneSignal v) (R.toKleeneSignal v)
    (by rw [FourValuedSignal.toKleeneSignal_mapTime]
        exact (FourValuedSignal.toKleeneSignal_spec _ hl v).1)
    (by rw [FourValuedSignal.toKleeneSignal_mapTime]
        exact (FourValuedSignal.toKleeneSignal_spec _ hr v).1) I
  simp only [FourValuedSignal.toKleeneSignal_mapTime] at hK
  obtain ⟨hvmn, hmn⟩ := hK Kleene.ff
  obtain ⟨hvmx, hmx⟩ := hK Kleene.tt
  -- the result is the pair of the lower until and the part where the two differ
  unfold FourValuedSignal.untilFloat
  dsimp only
  set mn := (L.toKleeneSignal Kleene.ff).untilFloat I (R.toKleeneSignal Kleene.ff) with hmnd
  set mx := (L.toKleeneSignal Kleene.tt).untilFloat I (R.toKleeneSignal Kleene.tt) with hmxd
  -- the part where the two differ is Boolean
  have hC : (KleeneSignal.combine (fun (args : Fin 2 → Kleene) (_ : Unit) =>
      Kleene.fromBool (decide (args 0 ≠ args 1))) ![mn, mx] ()).mapTime toReal =
      KleeneSignal.combine (fun (args : Fin 2 → Kleene) (_ : Unit) =>
        Kleene.fromBool (decide (args 0 ≠ args 1))) ![mn.mapTime toReal, mx.mapTime toReal] () := by
    rw [KleeneSignal.combine_mapTime]; congr 1; funext k; fin_cases k <;> rfl
  obtain ⟨inc', hinc', hvF, hF⟩ := FourValuedSignal.minMax_spec _ _ _ hvmn hvmx hC
  rw [KleeneSignal.toBoolSignal?_mapTime, Option.map_eq_some_iff] at hinc'
  obtain ⟨inc, hinc, rfl⟩ := hinc'
  obtain ⟨e, he, -, hE⟩ := FourValuedSignal.until_spec _ _ hl hr I.toRealInterval
  refine ⟨⟨mn, inc⟩, e, by rw [hinc]; rfl, he, hvF, fun t ht => ?_⟩
  -- both are inconclusive where the two untils differ, and their value else
  obtain ⟨f1, f2⟩ := hF t ht
  obtain ⟨e1, e2, -, -⟩ := hE t ht
  rw [hmn t ht, hmx t ht] at f1 f2
  by_cases h : (((L.mapTime toReal).toKleeneSignal Kleene.ff).until I.toRealInterval
      ((R.mapTime toReal).toKleeneSignal Kleene.ff)).at t = (((L.mapTime toReal).toKleeneSignal
        Kleene.tt).until I.toRealInterval ((R.mapTime toReal).toKleeneSignal Kleene.tt)).at t
  · exact (f2 h).trans (e2 h).symm
  · exact (f1.mpr h).trans (e1.mpr h).symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
