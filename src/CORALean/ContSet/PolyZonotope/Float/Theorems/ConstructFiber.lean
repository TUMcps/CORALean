module

public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Theorems.Basic
public import CORALean.ContSet.PolyZonotope.Float.Theorems.CompactGensFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.PickFiber

@[expose] public section

/-!
# CORA's constructor keeps every fiber

Dropping the zero generators (`pick_fiber`), adding the equal exponent columns
(`compactGens_fiber`) and ordering the columns (`pick_fiber`) each keep the factor values.

## Inputs
* `pZ` – polynomial zonotope
* `order` – column order of CORA's constructor
* `a` – factor values
* `x` – point

## Hypotheses
* `ha` – the factor values lie in the unit box
* `hx` – the point is in the fiber of `pZ` at `a`

## Conclusion
* the point is in the fiber of the result at `a`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A point of the fiber of `pZ` at `a` is one of the fiber of the result at `a`. -/
theorem PolyZonotope.construct_fiber (pZ : PolyZonotope (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) {a : Fin pZ.p → ℝ} (ha : ∀ k, |a k| ≤ 1)
    {x : Vec ℝ n} (hx : x ∈ pZ.fiber a) : -- --- CONCL ---
    x ∈ (pZ.construct order).fiber
      (fun k => a (Fin.cast (PolyZonotope.construct_p pZ order) k)) := by -- --- PROOF ---
  -- any set given by the three steps of the definition, the factors' cast kept out of them
  have key : ∀ (m₁ : ℕ) (i₁ : Fin m₁ → ℕ) (m₂ : ℕ) (i₂ : Fin m₂ → ℕ)
      (Q : PolyZonotope (Vec 𝕋 n)) (hQ : Q.p = pZ.p),
      Q = (pZ.pick m₁ i₁).compactGens.pick m₂ i₂ → x ∈ Q.fiber (fun k => a (Fin.cast hQ k)) := by
    intro m₁ i₁ m₂ i₂ Q hQ hQe
    have h₁ := PolyZonotope.pick_fiber pZ m₁ i₁ hx
    have h₂ := PolyZonotope.compactGens_fiber _ (fun k => ha _) h₁
    have h₃ := PolyZonotope.pick_fiber _ m₂ i₂ h₂
    subst hQe
    exact h₃
  exact key _ _ _ _ _ _ rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
