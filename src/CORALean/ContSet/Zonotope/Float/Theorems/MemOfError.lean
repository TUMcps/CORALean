module

public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.OfError

@[expose] public section

/-!
# An error box lies in its zonotope

A point of the box `I` lies in `Zonotope.ofError I`.

## Inputs
* `I` – box
* `x` – point

## Hypotheses
* `hx` – point in the box

## Conclusion
* point in the zonotope of the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mem_ofError {I : Interval (Vec 𝕋 n)} {x : Vec ℝ n}
    (hx : x ∈ I.toSet) : x ∈ (Zonotope.ofError I).toSet := by
  refine ⟨0, ⟨fun _ => 0, fun _ => by simp, ?_⟩, x, hx, zero_add x⟩
  have h0 : (InflatedContSet.nominal (Zonotope.ofError I) : Real.Zonotope (Vec ℝ n)).c = 0 :=
    funext fun i => toReal_zero
  simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
