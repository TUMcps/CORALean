module

public import CORALean.NN.Layers.Operations.ProductLineBackward
public import CORALean.NN.Layers.Theorems.ProductBackwardLe
public import CORALean.NN.Layers.Theorems.ProductLineEncloses

@[expose] public section

/-!
# CROWN's step through a product holds on its set

For operands in the set and in their box, the row on them with its constant is at most the row on
the products with the constant before. The offsets are those of `productLine_encloses`, the step is
`productBackward_le`.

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
* `β` – factors of the point
* `s` – its part within the radii
* `x` – the operands

## Hypotheses
* `hτ` – the least scale is positive
* `hw₁` – the first margin is not negative
* `hw₂` – the second margin is not negative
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

theorem productLineBackward_le (p : ℕ) {τ w₁ w₂ : 𝕋} (hτ : 0 < toReal τ) (hw₁ : 0 ≤ toReal w₁)
    (hw₂ : 0 ≤ toReal w₂) (cx : Vec 𝕋 (n + n)) (Gx : Mat 𝕋 (n + n) q) (r l u Λ : Vec 𝕋 (n + n))
    (cΛ : 𝕋) {β : Fin q → ℝ} (hβ : ∀ j, |β j| ≤ 1) {s x : Vec ℝ (n + n)}
    (hs : ∀ k, |s k| ≤ toReal (r k))
    (hx : ∀ k, x k = toReal (cx k) + (∑ j, toReal (Gx k j) * β j + s k))
    (hlu : ∀ k, toReal (l k) ≤ x k ∧ x k ≤ toReal (u k)) : -- --- CONCL ---
    let S := productLineBackward p τ w₁ w₂ cx Gx r l u Λ cΛ
    ∑ k, toReal (S.1 k) * x k + toReal S.2 ≤
      toReal cΛ + ∑ i : Fin n, toReal (Λ (Fin.castAdd n i)) *
        (x (Fin.castAdd n i) * x (Fin.natAdd n i)) := by -- --- PROOF ---
  have get : ∀ {N : ℕ} (f : Fin N → 𝕋 × 𝕋) (k : Fin N), (Vector.ofFn f).get k = f k :=
    fun f k => by rw [Vector.get]; simp
  refine productBackward_le _ _ _ l u Λ cΛ hlu (fun i => ?_) fun i => ?_
  · -- the line of the pair
    have h := productLine_encloses p hτ hw₁ hw₂ (cx (Fin.castAdd n i)) (cx (Fin.natAdd n i))
      (Gx (Fin.castAdd n i)) (Gx (Fin.natAdd n i)) (r (Fin.castAdd n i)) (r (Fin.natAdd n i)) hβ
      (hs (Fin.castAdd n i)) (hs (Fin.natAdd n i))
    dsimp only at h
    rw [← hx, ← hx, abs_le] at h
    simp only [Fin.addCases_left, productDerivative, Fin.addCases_right, get]
    generalize productLine p τ w₁ w₂ (cx (Fin.castAdd n i)) (cx (Fin.natAdd n i))
      (Gx (Fin.castAdd n i)) (Gx (Fin.natAdd n i)) (r (Fin.castAdd n i))
      (r (Fin.natAdd n i)) = P at h ⊢
    constructor <;> linarith [h.1, h.2, subDown_le_sub P.1 P.2, add_le_addUp P.1 P.2]
  · simp only [Fin.addCases_right, toReal_zero, le_refl, and_self]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
