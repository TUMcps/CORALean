module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The heuristics of the set-based verification over floats

CORA's `computeHeuristic` of `neuralNetwork/verify` as CORA.cpp's `priv_compute_heuristic` and the
lambdas of `priv_register_heuristics` compute it, operation by operation: the score of every neuron
(or input dimension) by the heuristic's name, from its bounds, approximation error, sensitivity
and F-radius gradient; verify splits or constrains the best ones. A neuron is no candidate (`none`,
CORA's `-inf`) where `onlyUnstable` and it is stable, or where it was split before (its id
`firstId + i` up to sign among `splits`). An unknown name scores no neuron.

## Inputs
* `name` – the heuristic
* `l` – lower bounds
* `u` – upper bounds
* `er` – approximation errors
* `s` – sensitivities
* `grad` – gradients of the F-radius
* `offset` – CORA's offset of a gradient score
* `splits` – the signed ids of the neurons split before
* `firstId` – the id of the first neuron
* `onlyUnstable` – whether a stable neuron is no candidate

## Output
* the score of every candidate, `none` for no candidate
-/

-- Authors:       Claude Opus 5.5
-- Written:       03-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The scores of the heuristic `name`, `none` where a neuron is no candidate. -/
def SetBasedNet.computeHeuristic (name : String) (l u er s grad : Vec 𝕋 n) (offset : 𝕋)
    (splits : List ℤ) (firstId : ℕ) (onlyUnstable : Bool) : Fin n → Option 𝕋 :=
  fun i =>
    -- the smaller distance of the bounds to zero, and the gradient off zero
    let unstable := if ltStrict (neg (l i)) (u i) then neg (l i) else u i
    let g := addUp (absolute (grad i)) offset
    let width := subUp (u i) (l i)
    let score : Option 𝕋 := match name with
      | "input-radius" => some (half width)
      | "least-unstable" => some (divUp (s i) unstable)
      | "least-unstable-gradient" => some (divUp g unstable)
      | "most-unstable" => some (mulUp unstable (s i))
      | "gap-sensitivity" =>
        let gap := divUp (mulUp (neg (l i)) (u i)) width
        some (mulUp (if le gap gap then gap else zero) (s i))
      | "product-sensitivity" => some (mulUp (mulUp (neg (l i)) (u i)) (s i))
      | "centered-sensitivity" =>
        some (mulUp (subUp one (divUp (absolute (addUp (l i) (u i))) width)) (s i))
      | "most-sensitive-approx-error" => some (mulUp (er i) (s i))
      | "most-sensitive-input-radius" => some (mulUp (half width) (s i))
      | "zono-norm-gradient" | "fsb" => some (mulUp g (er i))
      | _ => none
    -- a stable neuron, and a neuron split before, are no candidates
    let stable := onlyUnstable && !(ltStrict (l i) zero && ltStrict zero (u i))
    let split := splits.any fun id => id.natAbs = firstId + i.val
    if stable || split then none else score

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
