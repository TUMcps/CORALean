module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Definitions.CrownPass

@[expose] public section

/-!
# CROWN's gradients through a chain

The reverse of CORA.cpp's `priv_backward_lower` through the layers of one chain, from what the
layers after it give: the row back to the inputs, and for a point of the inputs what each layer
gives. The next layer's input is taken on the lines that the row reads. Only tuning: no bound rests
on it.

## Inputs
* none

## Output
* the row on the inputs, and per ReLU layer the gradient of the lower slopes, the layer's input and
  the loss of the upper lines' offsets
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.sweepBack : {n k : ℕ} → CrownNet 𝕋 n k →
    CrownPass 𝕋 k → CrownPass 𝕋 n
  | _, _, .nil, s => s
  | _, _, .linear W b rest, s =>
    let (ν, next) := rest.sweepBack s
    -- the row through `Wᵀ`; the point through `W x + b`
    (Vector.ofFn fun j => dotUp (fun i => ν.get i) fun i => W i j,
      fun x => next (Vector.ofFn fun i => addUp (dotUp (fun j => x.get j) (W i)) (b i)))
  | _, _, .act p l u sl bl su bu rest, s =>
    let (ν, next) := rest.sweepBack s
    let pos (i : Fin _) : 𝕋 := maximum (ν.get i) zero
    let neg' (i : Fin _) : 𝕋 := minimum (ν.get i) zero
    -- the row through its lines; the point through the lines the row reads
    (Vector.ofFn fun i => addUp (mulUp (pos i) (sl i)) (mulUp (neg' i) (su i)),
      fun x => (Array.ofFn fun i =>
          if !p i && ltStrict zero (u i) && ltStrict (l i) zero then mulUp (x.get i) (pos i)
            else zero,
          x.toArray, Array.ofFn fun i => mulUp (neg (neg' i)) (bu i)) ::
        next (Vector.ofFn fun i => if p i then x.get i else
          if ltStrict zero (ν.get i) then addUp (mulUp (x.get i) (sl i)) (bl i) else
            if ltStrict (ν.get i) zero then addUp (mulUp (x.get i) (su i)) (bu i) else zero))
  | _, _, .split m rest, s =>
    let (ν, next) := rest.sweepBack s
    (Vector.ofFn fun i => addUp (ν.get i) (m i), next)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
