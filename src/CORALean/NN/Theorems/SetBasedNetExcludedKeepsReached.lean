module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Theorems.SetBasedNetExcludedEqFalse

@[expose] public section

/-!
# What lower bounds that hold exclude is not reached

Where every row's lower bound of a box holds, no polytope that they exclude is reached from it.

## Inputs
* `H` – what a remembered side says about an input
* `f` – the network
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `x` – the box's center
* `r` – the box's radius
* `c` – its case
* `lower` – its rows' lower bounds
* `σ` – its remembered sides

## Hypotheses
* `hS` – the bounds hold on the box

## Conclusion
* the exclusions of the bounds are sound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.excluded_keepsReached {H : SetBasedNet.Side → Vec ℝ n → Prop}
    {f : Vec ℝ n → Vec ℝ k} {A : Fin P → Mat 𝕋 K k} {b : Fin P → Vec 𝕋 K} {pc : Fin P → ℕ}
    {margin : 𝕋} {x r : Vector 𝕋 n} {c : ℕ} {lower : Array 𝕋} {σ : List SetBasedNet.Side}
    (hS : SetBasedNet.RowsHold H f A b (x, r, c, lower, σ)) :
    SetBasedNet.KeepsReached H f A b pc margin x r c σ
      (SetBasedNet.excluded K margin pc lower c) :=
  fun z hz hσ p hpc hbad => SetBasedNet.excluded_eq_false margin pc _ hpc fun i =>
    (hS z hz hσ p i).trans (hbad i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
