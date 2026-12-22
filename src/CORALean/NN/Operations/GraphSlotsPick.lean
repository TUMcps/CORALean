module

public import CORALean.NN.Definitions.GraphSlots
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The neurons whose errors get a generator

CORA.cpp's order of the error slots: by decreasing score, ties in index order; every neuron in order
where there are slots for all.

## Inputs
* `n` – the neurons
* `s` – the slots
* `ρ` – the errors' radii

## Output
* the neurons, a generator each in this order
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphSlots.pick {n : ℕ} (s : GraphSlots 𝕋) (ρ : Vec 𝕋 n) : List (Fin n) :=
  match s with
  | .all => List.finRange n
  | .largest count weight => first count fun i =>
      match weight[i.val]? with
      | some w => mulUp (ρ i) w
      | none => ρ i
  | .nonzero => first ((List.finRange n).countP fun i => ltStrict zero (ρ i)) ρ
where
  /-- The first `count` neurons by decreasing score; all in order where there are no more. -/
  first (count : ℕ) (score : Fin n → 𝕋) : List (Fin n) :=
    if n ≤ count then List.finRange n else
      ((List.finRange n).mergeSort fun i j => le (score j) (score i)).take count

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
