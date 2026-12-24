module

public import CORALean.NN.Definitions.SetBasedNetBounding
public import CORALean.NN.Operations.ActNetRecord
public import CORALean.NN.Operations.SetBasedNetBetterRows
public import CORALean.NN.Operations.SetBasedNetExcluded
public import CORALean.NN.Operations.ZonotopeOfRadii
public import CORALean.NN.Operations.CrownBackwardBoundFloat

@[expose] public section

/-!
# CROWN's output bound for a chain with sigmoid or tanh

For the polytopes that the zonotope leaves open in some box, row by row the better of the zonotope's
bound and CROWN's backward bound through the lines of the box's forward pass: CORA.cpp's
`backward_bound`.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `A` – rows of the polytopes
* `b` – offsets of the rows
* `pc` – the case of each polytope
* `margin` – the margin

## Output
* the bounding of a run
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {P K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.crownBounding {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (A : Fin P → Mat 𝕋 K k) (b : Fin P → Vec 𝕋 K) (pc : Fin P → ℕ) (margin : 𝕋) :
    SetBasedNet.Bounding 𝕋 n := fun sets =>
  -- 1. the polytopes that the zonotope leaves open in some box
  let open' : Vector Bool P := Vector.ofFn fun p => sets.any fun (_, _, c, lower, _) =>
    !(SetBasedNet.excluded K margin pc lower c).getD p.val true
  -- 2. CROWN's backward bound of their rows, where it is better
  sets.map fun (x, r, c, lower, _) =>
    let F := N.record (Zonotope.ofRadii gens x r)
    let lower := SetBasedNet.betterRows b open'.get
      (fun p i => F.backwardBound (A p i) (fun j => x.get j) fun j => r.get j) lower
    (lower, SetBasedNet.excluded K margin pc lower c, [])

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
