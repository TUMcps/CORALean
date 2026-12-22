module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Operations.CrownNeuronLines
public import Mathlib.Data.Sign.Defs

@[expose] public section

/-!
# A recorded ReLU chain at a node of ReLU splits, with given slopes and multipliers

CORA.cpp's `priv_backward_lower` with `split_sign`, `alpha` and `beta`. A split neuron's bounds are
cut at zero on its side; the lines are CROWN's there (`crownReluLines`), a crossing neuron's lower
slope `α`'s entry where there is one, else CROWN's `0` or `1`; and the row on the neuron's input
gains `max(β, 0) σ`, a Lagrangian term: `σ z ≤ 0` on the node's inputs. Without splits (`σ = []`) it
is the plain backward pass at the slopes `α`.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain, its activations ReLUs
* `σ` – the signs of the splits, one entry per ReLU layer: `1` inactive, `-1` active, `0` not split
* `α` – the lower slopes, one entry per ReLU layer
* `β` – the multipliers, one entry per ReLU layer

## Output
* the chain with the node's bounds, lines and rows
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

def CrownNet.withNode {n k : ℕ} (F : CrownNet 𝕋 n k) (σ : List (Array SignType))
    (α β : List (Array 𝕋)) : CrownNet 𝕋 n k :=
  match F with
  | .nil => .nil
  | .linear W b rest => .linear W b (rest.withNode σ α β)
  | .split _ rest => rest.withNode σ α β
  | .act p l u _ _ _ _ rest =>
    let s (i : Fin _) : SignType := (σ.headD #[]).getD i.val 0
    -- 1. the bounds cut at zero on the side of a split neuron
    let lo := Vector.ofFn fun i =>
      if s i = -1 then maximum (l i) (minimum (u i) zero) else l i
    let up := Vector.ofFn fun i =>
      if s i = 1 then minimum (u i) (maximum (lo.get i) zero) else u i
    -- 2. CROWN's lines there
    let lines := Vector.ofFn fun i =>
      crownNeuronLines (p i) (α.headD #[])[i.val]? (lo.get i) (up.get i)
    let act := CrownNet.act p (fun i => lo.get i) (fun i => up.get i) (fun i => (lines.get i).1)
      (fun i => (lines.get i).2.1) (fun i => (lines.get i).2.2.1) (fun i => (lines.get i).2.2.2)
      (rest.withNode σ.tail α.tail β.tail)
    if σ.isEmpty then act else
      -- 3. the multipliers of the splits, `max(β, 0) σ`
      let m := Vector.ofFn fun i =>
        let b := maximum ((β.headD #[]).getD i.val zero) zero
        if s i = 1 then b else if s i = -1 then neg b else zero
      .split (fun i => m.get i) act

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
