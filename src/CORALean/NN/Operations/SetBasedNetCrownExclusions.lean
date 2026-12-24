module

public import CORALean.NN.Definitions.SetBasedNetSlopeOptions
public import CORALean.NN.Operations.SetBasedNetBetterRows
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.CrownNetBestBound

@[expose] public section

/-!
# The polytopes a box excludes after CROWN's optimized slopes

CORA.cpp's `aux_crown_alpha_excluded`: for the polytopes that a box has not excluded, row by row
the better of its lower bound and the best of CROWN's bounds over the ascent of the slopes
(`CrownNet.bestBound`); what these bounds exclude is excluded as well. The record of the box's
forward pass at given slopes is the caller's.

## Inputs
* `make` – the record at slopes per activation layer, none for CROWN's
* `start` – the slopes before the first step
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `o` – the steps of the ascent and Adam's numbers
* `x` – the box's center
* `r` – the box's radius
* `c` – its case
* `lower` – its rows' lower bounds so far
* `e` – the polytopes excluded so far

## Output
* the excluded polytopes and the ascent's bounds, none where the box is closed
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.crownExclusions (make : List (Array 𝕋) → CrownNet 𝕋 n k) (start : List (Array 𝕋))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋)
    (o : SetBasedNet.SlopeOptions 𝕋) (x r : Vector 𝕋 n) (c : ℕ) (lower : Array 𝕋) (e : List Bool) :
    List Bool × List (Array 𝕋) :=
  if e.all id then (e, []) else
  let better := SetBasedNet.betterRows b (fun p => !e.getD p.val true)
    (fun p i => CrownNet.bestBound make start (A p i) (fun j => x.get j) (fun j => r.get j)
      o.toAdamOptions o.steps o.step) lower
  (List.zipWith (· || ·) e (SetBasedNet.excluded K margin pc better c), [better])

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
