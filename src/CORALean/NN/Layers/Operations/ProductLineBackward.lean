module

public import CORALean.NN.Layers.Operations.ProductBackward
public import CORALean.NN.Layers.Operations.Basic
public import CORALean.NN.Layers.Operations.ProductLine

@[expose] public section

/-!
# CROWN's step through a product at the line of its set

The slope is the derivative at the center, `[c_b; c_a]` (`productDerivative`), the offsets are
`productLine`'s less and plus its error, zero for the outputs' zero half, and `productBackward`
takes the row through.

## Inputs
* `p` – digits of the square root
* `τ` – least scale
* `w₁` – relative margin of the band
* `w₂` – relative margin of the centers
* `cx` – centers of the operands `[a; b]`
* `Gx` – their generators, a row per operand
* `r` – their radii besides the generators
* `l` – lower ends of the operands
* `u` – upper ends of the operands
* `Λ` – row on the outputs
* `cΛ` – constant of the row

## Output
* the row on the operands and its constant
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def productLineBackward (p : ℕ) (τ w₁ w₂ : 𝕋) (cx : Vec 𝕋 (n + n)) (Gx : Mat 𝕋 (n + n) q)
    (r l u Λ : Vec 𝕋 (n + n)) (cΛ : 𝕋) : Vec 𝕋 (n + n) × 𝕋 :=
  -- the lines, each pair's once
  let L := Vector.ofFn fun i : Fin n =>
    productLine p τ w₁ w₂ (cx (Fin.castAdd n i)) (cx (Fin.natAdd n i)) (Gx (Fin.castAdd n i))
      (Gx (Fin.natAdd n i)) (r (Fin.castAdd n i)) (r (Fin.natAdd n i))
  productBackward (productDerivative cx)
    (Fin.addCases (fun i => subDown (L.get i).1 (L.get i).2) fun _ => zero)
    (Fin.addCases (fun i => addUp (L.get i).1 (L.get i).2) fun _ => zero) l u Λ cΛ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
