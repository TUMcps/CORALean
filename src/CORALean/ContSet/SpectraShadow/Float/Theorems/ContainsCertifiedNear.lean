module

public import CORALean.ContSet.SpectraShadow.Float.Operations.ContainsCertified
public import CORALean.ContSet.SpectraShadow.Float.Theorems.LmiHoldsSound
public import CORALean.ContSet.SpectraShadow.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# A point that CORA.cpp finds in a shadow is near it

At `reach` zero it is a point of the shadow.

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality
* `hints` – the solver's variables
* `p` – point
* `reach` – how far the point may lie from the set

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* a point of the shadow that differs from `p` in no coordinate by more than `reach`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.containsCertified_near {S : SpectraShadow 𝕋 (Vec 𝕋 n)} {H : HalfspaceRows 𝕋}
    {hints : List (Array 𝕋)} {p : Vec 𝕋 n} {reach : 𝕋}
    (h : S.containsCertified H hints p reach = true) : -- --- CONCL ---
    ∃ x ∈ InflatedContSet.nominalSet S,
      ∀ i, |x i - toReal (p i)| ≤ toReal reach := by -- --- PROOF ---
  simp only [SpectraShadow.containsCertified, List.any_eq_true] at h
  obtain ⟨b, -, y, -, h⟩ := h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  -- the point of the variables that passed
  refine ⟨_, SpectraShadow.mem_nominalSet_iff.mpr ⟨_, SpectraShadow.lmiHolds_sound h.1,
    fun i => rfl⟩, fun i => ?_⟩
  have := h.2 i
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs] at this
  push_cast at this
  simpa only [ToRat.toReal_toRat] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
