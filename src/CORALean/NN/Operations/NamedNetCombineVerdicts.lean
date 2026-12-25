module

public import CORALean.NN.Definitions.CrownBab
public import CORALean.NN.Operations.NamedNetViolatesAt

@[expose] public section

/-!
# The verdict of a verification from the answers of its steps

CORA.cpp's `NeuralNetwork::verify`: a check of the root boxes, an attack, the branch and bound and
the attack again, each optional; a step ended by a deadline or an error answers `unknown`. The first
`verified` decides, or the first point that the check accepts; after a refused one the next step
does. The check rounds the point to binary32, moves it into the box of a case, if it is no farther
outside than the binary32 ends, and asks `NamedNet.violatesAt`, not a float function as the checks
within a search (`SetBasedNet.confirm`). The verdict holds the moved point.

## Inputs
* `d` – reduction depth of the elementary functions
* `G` – the network
* `near` – the nearest binary32 number
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope

## Output
* the verdict, with the point it rests on
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k K P : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The point of the first case that accepts `x`, rounded to binary32 and moved into its box. -/
@[step_of NamedNet.combineVerdicts]
def NamedNet.step_confirm (d : ℕ) (G : NamedNet 𝕋 [n] k) (near : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vec 𝕋 n) : Option (Vec 𝕋 n) :=
  let x := Vector.ofFn fun i => near (x i)
  (lo.zip hi).zipIdx.findSome? fun ((l, u), c) =>
    let moved := Vector.ofFn fun i => minimum (maximum x[i] (l i)) (u i)
    if (List.finRange n).all (fun i => le (near (l i)) x[i] && le x[i] (near (u i))) &&
        G.violatesAt d [l] [u] A b (fun p => if pc p = c then 0 else 1) moved.get then
      some moved.get
    else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The verdict of the answers of the steps, in their order. -/
def NamedNet.combineVerdicts (d : ℕ) (G : NamedNet 𝕋 [n] k) (near : 𝕋 → 𝕋) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) :
    List (CrownBab.Verdict (Vec 𝕋 n)) → CrownBab.Verdict (Vec 𝕋 n)
  | [] => .unknown
  | .verified :: _ => .verified
  | .unknown :: steps => combineVerdicts d G near lo hi A b pc steps
  | .falsified x :: steps =>
    match G.step_confirm d near lo hi A b pc x with
    | some y => .falsified y
    | none => combineVerdicts d G near lo hi A b pc steps

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
