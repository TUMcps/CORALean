module

public import CORALean.NN.Layers.Operations.ProductPlaneBackward
public import CORALean.NN.Layers.Operations.ProductSetPlane

@[expose] public section

/-!
# CROWN's step through a product at mixed planes

CORA.cpp's step of `aux_optimized` at a product: `productPlaneBackward` with `productSetPlane` per
product, the line of the set mixed with McCormick's planes by the row's own `mix` and `side`, both
cut to `[0, 1]`.

## Inputs
* `p` – digits of the square root
* `τ` – least scale
* `w₁` – relative margin of the band
* `w₂` – relative margin of the centers
* `w` – relative margin of the mix
* `mix` – share of McCormick's planes, per product
* `side` – share of the first of the two, per product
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

def productSetPlaneBackward (p : ℕ) (τ w₁ w₂ w : 𝕋) (mix side : Vec 𝕋 n) (cx : Vec 𝕋 (n + n))
    (Gx : Mat 𝕋 (n + n) q) (r l u Λ : Vec 𝕋 (n + n)) (cΛ : 𝕋) : Vec 𝕋 (n + n) × 𝕋 :=
  -- the planes of each product, below and above, once
  let plane (up : Bool) := Vector.ofFn fun i : Fin n =>
    productSetPlane p τ w₁ w₂ w up (mix i) (side i) (l (Fin.castAdd n i)) (u (Fin.castAdd n i))
      (l (Fin.natAdd n i)) (u (Fin.natAdd n i)) (cx (Fin.castAdd n i)) (cx (Fin.natAdd n i))
      (Gx (Fin.castAdd n i)) (Gx (Fin.natAdd n i)) (r (Fin.castAdd n i)) (r (Fin.natAdd n i))
  let L := plane false
  let U := plane true
  productPlaneBackward L.get U.get l u Λ cΛ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
