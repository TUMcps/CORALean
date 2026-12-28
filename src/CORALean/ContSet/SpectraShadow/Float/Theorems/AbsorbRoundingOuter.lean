module

public import CORALean.ContSet.InflatedContSet.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.OriginExact
public import CORALean.ContSet.SpectraShadow.Float.Theorems.AbsorbRoundingNominal

@[expose] public section

/-!
# `SpectraShadow.absorbRounding` loses no point

Read back through `ContSetLike`: the set lies in the nominal set of `absorbRounding`, and that box
is the origin, so it lies in the whole.

## Inputs
* `S` – spectrahedral shadow

## Hypotheses
* none

## Conclusion
* `absorbRounding` contains the set
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       15-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `absorbRounding` contains the set. -/
theorem SpectraShadow.absorbRounding_outer (S : SpectraShadow 𝕋 (Vec 𝕋 n)) : -- --- CONCL ---
    S.toSet ⊆ S.absorbRounding.toSet := by -- --- PROOF ---
  -- either way the box left over is the origin
  have h : S.absorbRounding.I_error = Interval.origin n := by
    unfold SpectraShadow.absorbRounding
    split_ifs <;> rfl
  refine (S.absorbRounding_nominal).trans (nominalSet_subset_toSet ?_)
  show (0 : Vec ℝ n) ∈ (S.absorbRounding.I_error : Interval (Vec 𝕋 n)).toSet
  rw [h, Interval.origin_exact]
  exact Set.mem_singleton _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
