module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The sensitivities that order the error slots

CORA.cpp's `ZonoNet::sensitivity` at a point: at every ReLU the sums over the outputs of the
absolute values of the Jacobian. `approx_error_order` `"sensitivity*length"` multiplies the errors
by them. Only an order: no enclosure rests on it.

## Inputs
* `n` – the inputs
* `L` – the layers
* `x` – the point

## Output
* the sums, one entry per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows of the outputs' Jacobian at `x`, and the sums of its absolute values per ReLU layer. -/
@[step_of ReluLayer.slotWeights]
def ReluLayer.step_jacobian (n : ℕ) :
    List (ReluLayer 𝕋) → Vector 𝕋 n → List (Vector 𝕋 n) × List (Array 𝕋)
  | [], _ =>
    ((List.finRange n).map fun i => Vector.ofFn fun j => if j = i then one else zero, [])
  | L :: rest, x =>
    if h : L.c = n then
      -- 1. the layer at the point, and the Jacobian of the layers after it
      let z : Vector 𝕋 L.m := Vector.ofFn fun i =>
        addUp (dotUp (L.W i) fun j => x.get (Fin.cast h j)) (L.b i)
      let (S, sums) := ReluLayer.step_jacobian L.m rest
        (if L.relu then Vector.ofFn fun i => if L.pass i then z.get i else maximum (z.get i) zero
          else z)
      -- 2. through the ReLU's derivative, and the sums there
      let S := if L.relu then S.map fun row => Vector.ofFn fun i =>
        if L.pass i || ltStrict zero (z.get i) then row.get i else zero else S
      let sums := if L.relu then (Array.ofFn fun i : Fin L.m =>
        S.foldl (fun a row => addUp a (absolute (row.get i))) zero) :: sums else sums
      -- 3. through the map
      (S.map fun row => Vector.ofFn fun j =>
        dotUp (fun i => row.get i) fun i => L.W i (Fin.cast h.symm j), sums)
    else ([], [])


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.slotWeights (n : ℕ) (L : List (ReluLayer 𝕋)) (x : Vector 𝕋 n) : List (Array 𝕋) :=
  (ReluLayer.step_jacobian n L x).2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
