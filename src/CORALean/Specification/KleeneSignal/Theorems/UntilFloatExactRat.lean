module

public import CORALean.Specification.KleeneSignal.Theorems.UntilFloatSound
public import CORALean.Specification.PointSegmentSignal.Theorems.UntilFloatExactRat
public import CORALean.Specification.STLInterval.Theorems.Basic

@[expose] public section

/-!
# Over exact rationals the three-valued until is that over the reals

The untils of both refinements are exact there (`PointSegmentSignal.untilFloat_exactRat`), and they
determine where the result is `True` and `False` (`minMax_spec`), so also where it is `Unknown`.

## Inputs
* `L` – left signal
* `R` – right signal
* `I` – time interval

## Hypotheses
* `hl` – the left signal read as reals is valid
* `hr` – the right signal read as reals is valid

## Conclusion
* a valid signal that equals the until over ℝ at every time from 0 on
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic


-- =======================================  MAIN THEOREM  ======================================= --

theorem KleeneSignal.untilFloat_exactRat (L R : KleeneSignal ExactRat)
    (hl : (L.mapTime toReal).IsValid) (hr : (R.mapTime toReal).IsValid)
    (I : STLInterval ExactRat) : -- --- CONCL ---
    ((L.untilFloat I R).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((L.untilFloat I R).mapTime toReal).at t
        = ((L.mapTime toReal).until I.toRealInterval (R.mapTime toReal)).at t := by -- --- PROOF ---
  -- the two refinements' untils
  have hU : ∀ b, ((L.toBoolSignal b).untilFloat STLInterval.minusInward I (R.toBoolSignal b))
      = (L.toBoolSignal b).untilFloat STLInterval.minus I (R.toBoolSignal b) := fun b => by
    rw [show (STLInterval.minus : STLInterval ExactRat → _ → _) = STLInterval.minusInward from
      funext fun I => funext (STLInterval.minus_exactRat I)]
  set F : Bool → PointSegmentSignal ℝ := fun b =>
    ((L.toBoolSignal b).untilFloat STLInterval.minus I (R.toBoolSignal b)).mapTime toReal with hFd
  have hF : (L.untilFloat I R).mapTime toReal = ⟨F false, PointSegmentSignal.combine
      (fun (args : Fin 2 → Bool) (_ : Unit) => decide (args 0 ≠ args 1))
        ![F false, F true] ()⟩ := by
    simp only [KleeneSignal.untilFloat, KleeneSignal.mapTime, PointSegmentSignal.combine_mapTime,
      hU, hFd]
    congr 2
    funext k
    fin_cases k <;> rfl
  -- they are valid, as those of the signals read as reals, and equal to them
  have hv : ∀ b, (F b).IsValid := fun b => (PointSegmentSignal.intervalUntilFloat_spec _ _ _ I).2.1
  have hvE : ∀ b, (((L.mapTime toReal).toBoolSignal b).until I.toRealInterval
      ((R.mapTime toReal).toBoolSignal b)).IsValid := fun b =>
    (PointSegmentSignal.until_spec _ _ (KleeneSignal.toBoolSignal_spec _ hl b).1
      (KleeneSignal.toBoolSignal_spec _ hr b).1 _).1
  have hat : ∀ b t, 0 ≤ t → (F b).at t = (((L.mapTime toReal).toBoolSignal b).until
      I.toRealInterval ((R.mapTime toReal).toBoolSignal b)).at t := fun b t ht => by
    rw [← KleeneSignal.toBoolSignal_mapTime, ← KleeneSignal.toBoolSignal_mapTime]
    exact (PointSegmentSignal.untilFloat_exactRat _ _ I).2 t ht
  -- the results are determined by the two untils
  obtain ⟨hvF, hFat⟩ := KleeneSignal.minMax_spec _ _ (hv false) (hv true)
  obtain ⟨-, hEat⟩ := KleeneSignal.minMax_spec _ _ (hvE false) (hvE true)
  rw [hF]
  refine ⟨hvF, fun t ht => ?_⟩
  have h1 := hFat t ht
  rw [hat false t ht, hat true t ht] at h1
  have h2 := hEat t ht
  rw [← h1.1, ← h1.2] at h2
  -- two truth values with the same true and the same false are one
  have aux : ∀ a b : Kleene, (a = Kleene.tt ↔ b = Kleene.tt) → (a = Kleene.ff ↔ b = Kleene.ff) →
      b = a := by rintro (_ | _ | _) (_ | _ | _) <;> simp
  exact aux _ _ h2.1 h2.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
