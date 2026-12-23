module

public import CORALean.NN.Layers.Operations.ProductPlane

@[expose] public section

/-!
# The mixed plane of a product on a zonotope with bounds

What a row of CORA.cpp's backward pass reads at a product layer (`crown_product_steps`): the line
`c_b a + c_a b` of `productLine` on the recorded set, at its offset less or plus its error, mixed
with McCormick's planes at the operands' bounds by `productPlane`.

## Inputs
* `p` – the square root's Newton steps
* `τ` – the least scale of the product's line
* `w₁` – its margin's factor of the larger end
* `w₂` – its margin's factor of the centers' product
* `w` – the planes' margin's factor (CORA.cpp's `16 eps`)
* `up` – whether the plane is above `a b`
* `mix` – the part of McCormick's planes
* `side` – the part of the first of them
* `la` – lower bound of `a`
* `ua` – upper bound of `a`
* `lb` – lower bound of `b`
* `ub` – upper bound of `b`
* `ca` – center of `a`
* `cb` – center of `b`
* `Ga` – generators of `a`
* `Gb` – generators of `b`
* `ra` – radius of `a`'s interval center
* `rb` – radius of `b`'s interval center

## Output
* the plane's slope in `a`, its slope in `b` and its offset
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `productPlane` at the line of the set, its lower or upper offset. -/
def productSetPlane (p : ℕ) (τ w₁ w₂ w : 𝕋) (up : Bool) (mix side la ua lb ub ca cb : 𝕋)
    (Ga Gb : Fin q → 𝕋) (ra rb : 𝕋) : 𝕋 × 𝕋 × 𝕋 :=
  let L := productLine p τ w₁ w₂ ca cb Ga Gb ra rb
  productPlane w up mix side la ua lb ub cb ca (if up then addUp L.1 L.2 else subDown L.1 L.2)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
