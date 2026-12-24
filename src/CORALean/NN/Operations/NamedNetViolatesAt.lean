module

public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.NN.Operations.NamedNetEvaluateBox
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Whether a point is a counterexample

`x` lies in the box of a case, and every output in the box that `NamedNet.evaluateBox` gives at `x`
lies in a polytope of that case, each row summed from the left as CORA.cpp's confirm check does. At
round to nearest that box is one point and the check is CORA.cpp's; at a guaranteed dtype a `true`
is a proof (`NamedNet.violatesAt_sound`), whatever search found the point.

## Inputs
* `d` – reduction depth of the elementary functions
* `G` – the network
* `lo` – lower ends of the boxes, one per case
* `hi` – upper ends of the boxes
* `A` – rows of the unsafe polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `x` – the point

## Output
* whether the check holds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n k K P : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NamedNet.violatesAt (d : ℕ) (G : NamedNet 𝕋 [n] k) (lo hi : List (Vec 𝕋 n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ)
    (x : Vec 𝕋 n) : Bool :=
  match G.evaluateBox d (Interval.point x) with
  | none => false
  | some Y =>
    let Y := Y.materialise
    ((lo.zip hi).zipIdx).any fun ((l, u), c) =>
      (List.finRange n).all (fun i => le (l i) (x i) && le (x i) (u i)) &&
        (List.finRange P).any fun p => pc p == c && (List.finRange K).all fun r =>
          le ((List.finRange _).foldl (fun s j => addUp s
            (Interval.mulHi (A p r j) (A p r j) (Y.inf j) (Y.sup j))) zero) (b p r)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
