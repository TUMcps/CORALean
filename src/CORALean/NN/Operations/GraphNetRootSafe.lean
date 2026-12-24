module

public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.NN.Operations.GraphNetInDomain
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.SetBasedNetRowLowerBounds
public import CORALean.NN.Operations.SetBasedNetCenterBox
public import CORALean.NN.Operations.ZonotopeOfRadii

@[expose] public section

/-!
# `GraphNet.rootSafe`: a box checked by one zonotope of its moved inputs

CORA.cpp's `lean_root_check`: before the branch and bound, the box of a case is bounded once, by the
zonotope with a generator for each input of positive radius and none for the others, and the case is
safe where each of its unsafe polytopes has a row above the margin on the output's zonotope. For a
ReLU chain this is `SetBasedNet.verify`'s check with these inputs as `gens`; here the network is a
graph with any activations.

## Inputs
* `k` – the outputs
* `F` – the network
* `A` – rows of the unsafe polytopes, `P` polytopes of `K` rows
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – what a row's lower bound must exceed
* `lo` – lower ends of the box
* `hi` – upper ends of the box
* `c` – the box's case

## Output
* whether every polytope of the case is excluded
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n K P : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphNet.rootSafe {k : ℕ} (F : GraphNet 𝕋 [n] k) (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K)
    (pc : Fin P → ℕ) (margin : 𝕋) (lo hi : Vec 𝕋 n) (c : ℕ) : Bool :=
  let (x, r) := SetBasedNet.centerBox (Vector.ofFn lo) (Vector.ofFn hi)
  -- the moved inputs
  let gens := (List.finRange n).filter fun j => ltStrict zero (r.get j)
  let X := Zonotope.ofRadii gens x r
  let Y := (F.evaluateGraph X).materialise
  -- every relaxation was sound on its box
  F.inDomain X &&
    (SetBasedNet.excluded K margin pc (SetBasedNet.rowLowerBounds A b Y) c).all id

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
