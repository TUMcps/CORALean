module

public import CORALean.NN.Layers.Operations.ProductSetPlaneBackward
public import CORALean.NN.Layers.Theorems.ProductPlaneBackwardLe
public import CORALean.NN.Layers.Theorems.ProductSetPlaneHolds

@[expose] public section

/-!
# CROWN's step through a product holds at any mix

For operands in the set and in their box, the row on them with its constant is at most the row on
the products with the constant before, whatever `mix` and `side` a row takes. So the bound of every
step of an ascent on them holds, and the best of all steps.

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
* `β` – factors of the point
* `s` – its part within the radii
* `x` – the operands

## Hypotheses
* `hτ` – the least scale is positive
* `hw₁` – the first margin is not negative
* `hw₂` – the second margin is not negative
* `hw` – the margin of the mix is not negative
* `hβ` – the factors lie in `[-1, 1]`
* `hs` – the part is within the radii
* `hx` – `x` is the set's point there
* `hlu` – `x` lies in the box

## Conclusion
* the bound before the layer is at most the one after it
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n q : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem productSetPlaneBackward_le (p : ℕ) {τ w₁ w₂ w : 𝕋} (hτ : 0 < toReal τ)
    (hw₁ : 0 ≤ toReal w₁) (hw₂ : 0 ≤ toReal w₂) (hw : 0 ≤ toReal w) (mix side : Vec 𝕋 n)
    (cx : Vec 𝕋 (n + n)) (Gx : Mat 𝕋 (n + n) q) (r l u Λ : Vec 𝕋 (n + n)) (cΛ : 𝕋)
    {β : Fin q → ℝ} (hβ : ∀ j, |β j| ≤ 1) {s x : Vec ℝ (n + n)} (hs : ∀ k, |s k| ≤ toReal (r k))
    (hx : ∀ k, x k = toReal (cx k) + (∑ j, toReal (Gx k j) * β j + s k))
    (hlu : ∀ k, toReal (l k) ≤ x k ∧ x k ≤ toReal (u k)) : -- --- CONCL ---
    let S := productSetPlaneBackward p τ w₁ w₂ w mix side cx Gx r l u Λ cΛ
    ∑ k, toReal (S.1 k) * x k + toReal S.2 ≤
      toReal cΛ + ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) *
        (x (Fin.castAdd n i) * x (Fin.natAdd n i)) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} (f : Fin N → 𝕋 × 𝕋 × 𝕋) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  -- the planes of the set hold at the point
  have h := fun (up : Bool) (i : Fin n) => productSetPlane_holds p hτ hw₁ hw₂ hw up (mix i)
    (side i) (l (Fin.castAdd n i)) (u (Fin.castAdd n i)) (l (Fin.natAdd n i))
    (u (Fin.natAdd n i)) (cx (Fin.castAdd n i)) (cx (Fin.natAdd n i)) (Gx (Fin.castAdd n i))
    (Gx (Fin.natAdd n i)) (r (Fin.castAdd n i)) (r (Fin.natAdd n i)) hβ (hs _) (hs _) (hx _)
    (hx _) (hlu _).1 (hlu _).2 (hlu _).1 (hlu _).2
  refine productPlaneBackward_le _ _ l u Λ cΛ hlu (fun i => ?_) fun i => ?_
  · rw [get]
    simpa using h false i
  · rw [get]
    simpa using h true i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
