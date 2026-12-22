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
* `own` – the neurons to pick from

## Output
* the neurons, a generator each in this order
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphSlots.pick {n : ℕ} (s : GraphSlots 𝕋) (ρ : Vec 𝕋 n)
    (own : List (Fin n) := List.finRange n) : List (Fin n) :=
  match s with
  | .all => own
  | .largest count weight => first own count fun i =>
      match weight[i.val]? with
      | some w => mulUp (ρ i) w
      | none => ρ i
  | .nonzero => first own (own.countP fun i => ltStrict zero (ρ i)) ρ
  | .leaving pass s => s.pick ρ (own.filter fun i => !pass.getD i.val false)
where
  /-- The first `count` of the neurons by decreasing score; all in order where there are no more. -/
  first (own : List (Fin n)) (count : ℕ) (score : Fin n → 𝕋) : List (Fin n) :=
    if own.length ≤ count then own else
      (own.mergeSort fun i j => le (score j) (score i)).take count

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
