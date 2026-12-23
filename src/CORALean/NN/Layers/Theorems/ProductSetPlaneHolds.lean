module

public import CORALean.NN.Layers.Operations.ProductSetPlane
public import CORALean.NN.Layers.Theorems.ProductLineEncloses
public import CORALean.NN.Layers.Theorems.ProductPlaneHolds

@[expose] public section

/-!
# The mixed plane of a product on a zonotope holds

For operands `a`, `b` in the recorded set and within their bounds: the set's line holds by
`productLine_encloses`, its offset less or plus the error rounded outward, and `productPlane_holds`
mixes it with McCormick's planes.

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
* `β` – the factors, in `[-1, 1]`
* `sa` – the point of `a`'s interval center
* `sb` – the point of `b`'s interval center
* `a` – the first operand
* `b` – the second operand

## Hypotheses
* `hτ` – the least scale is positive
* `hw₁` – the line's first factor is not negative
* `hw₂` – its second factor is not negative
* `hw` – the planes' factor is not negative
* `hβ` – the factors lie in `[-1, 1]`
* `hsa` – `a`'s interval point is within its radius
* `hsb` – `b`'s interval point is within its radius
* `ha` – `a` is the set's point at the factors
* `hb` – so is `b`
* `hla` – `a` is at least its lower bound
* `hua` – `a` is at most its upper bound
* `hlb` – `b` is at least its lower bound
* `hub` – `b` is at most its upper bound

## Conclusion
* the mixed plane is above `a b` where `up`, below it else
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem productSetPlane_holds (p : ℕ) {τ w₁ w₂ w : 𝕋} (hτ : 0 < toReal τ) (hw₁ : 0 ≤ toReal w₁)
    (hw₂ : 0 ≤ toReal w₂) (hw : 0 ≤ toReal w) (up : Bool) (mix side la ua lb ub ca cb : 𝕋)
    (Ga Gb : Fin q → 𝕋) (ra rb : 𝕋) {β : Fin q → ℝ} (hβ : ∀ j, |β j| ≤ 1) {sa sb a b : ℝ}
    (hsa : |sa| ≤ toReal ra) (hsb : |sb| ≤ toReal rb)
    (ha : a = toReal ca + (∑ j, toReal (Ga j) * β j + sa))
    (hb : b = toReal cb + (∑ j, toReal (Gb j) * β j + sb))
    (hla : toReal la ≤ a) (hua : a ≤ toReal ua) (hlb : toReal lb ≤ b)
    (hub : b ≤ toReal ub) : -- --- CONCL ---
    let P := productSetPlane p τ w₁ w₂ w up mix side la ua lb ub ca cb Ga Gb ra rb
    let v := toReal P.1 * a + toReal P.2.1 * b + toReal P.2.2
    if up then a * b ≤ v else v ≤ a * b := by -- --- PROOF ---
  have hL := productLine_encloses p hτ hw₁ hw₂ ca cb Ga Gb ra rb hβ hsa hsb
  dsimp only at hL
  rw [← ha, ← hb, abs_le] at hL
  refine productPlane_holds hw up mix side la ua lb ub cb ca _ hla hua hlb hub ?_
  set L := productLine p τ w₁ w₂ ca cb Ga Gb ra rb
  cases up
  · simp only [Bool.false_eq_true, if_false]
    linarith [hL.1, subDown_le_sub L.1 L.2]
  · simp only [if_true]
    linarith [hL.2, add_le_addUp L.1 L.2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
