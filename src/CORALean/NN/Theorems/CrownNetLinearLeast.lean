module

public import CORALean.NN.Theorems.CrownNetBackwardRowLeast

@[expose] public section

/-!
# A row through a map is a lower bound

`CrownNet.backwardRow_least` for one map.

## Inputs
* `W` – the map
* `b` – the bias
* `ρ` – the row on the outputs
* `x` – the inputs

## Hypotheses
* `hρ` – the row's gap is not negative

## Conclusion
* the gap is not negative, and the row on the inputs lies below the one on the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.linear_least (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (ρ : CrownRow 𝕋 m)
    (hρ : ∀ j, 0 ≤ toReal (ρ.gap j)) (x : Vec ℝ n) :
    (∀ j, 0 ≤ toReal (((CrownNet.linear W b .nil).backwardRow ρ).gap j)) ∧
      ((CrownNet.linear W b .nil).backwardRow ρ).least x ≤
        ρ.least fun i => ∑ j, toReal (W i j) * x j + toReal (b i) :=
  CrownNet.backwardRow_least (.linear .nil) ρ hρ x trivial

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
