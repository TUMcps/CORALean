module

public import CORALean.NN.Operations.SetBasedNetZonotopeBounding
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse

@[expose] public section

/-!
# The bounding by the zonotope alone is sound

## Inputs
* `f` – the network
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed

## Hypotheses
* none

## Conclusion
* the bounding excludes no polytope that `f` reaches
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.zonotopeBounding_keepsReached (f : Vec ℝ n → Vec ℝ k) (A : Fin P → Mat 𝕋 K k)
    (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋) :
    (SetBasedNet.zonotopeBounding K margin pc : SetBasedNet.Bounding 𝕋 n).KeepsReached f A b pc
      margin := by
  intro sets hS
  rw [SetBasedNet.zonotopeBounding, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun S hmem z hz p hpc hbad => SetBasedNet.excluded_eq_false margin pc _ hpc fun i =>
    (hS S hmem z hz p i).trans (hbad i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
