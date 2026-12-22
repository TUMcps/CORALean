module

public import CORALean.NN.Definitions.CrownBabGuide
public import CORALean.NN.Operations.CrownNetNodeBound

@[expose] public section

/-!
# The bounds of a batch of nodes, by the run's own steps or at a guide's numbers

`CrownNet.nodeBound`, whose steps improve the slopes and multipliers, or CORA.cpp's
`crown_bab_search`: the slopes and multipliers come from `guide`, clamped to `[0, 1]` and `[0, ∞)`,
and one pass bounds the node there.

## Inputs
* `F` – the chain, its activations ReLUs
* `A` – the rows
* `b` – their offsets
* `x` – the box's center
* `r` – the box's radius
* `o` – the options
* `steps` – the run's own steps
* `guide` – where the slopes and multipliers come from, `none` for the run's own steps
* `first` – the number of the first node
* `nodes` – the nodes

## Output
* the nodes with the bounds of their rows
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k K : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.guidedBound (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K) (x r : Vec 𝕋 n)
    (o : CrownBab.Options 𝕋) (steps : ℕ) (guide : Option (CrownBab.Guide 𝕋)) (first : ℕ)
    (nodes : List (CrownBab.Node 𝕋 n K)) : List (CrownBab.Node 𝕋 n K) :=
  match guide with
  | none => F.nodeBound A b x r o steps nodes
  | some g => F.nodeBound A b x r o 0 (nodes.zipIdx.map fun (N, j) =>
      { N with rows := Vector.ofFn fun i =>
          let (α, β) := g (first + j) i.val
          { N.rows.get i with
            α := α.map (·.map clampUnit)
            β := β.map (·.map (maximum · zero)) } })

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
