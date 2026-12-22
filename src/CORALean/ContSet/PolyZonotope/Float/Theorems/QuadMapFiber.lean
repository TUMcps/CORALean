module

public import CORALean.ContSet.PolyZonotope.Float.Operations.QuadMap
public import CORALean.ContSet.PolyZonotope.Float.Theorems.AbsorbRoundingFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.BilinFiber
public import CORALean.ContSet.PolyZonotope.Real.Operations.QuadEval
public import CORALean.ContSet.PolyZonotope.Real.Theorems.BilinPoint

@[expose] public section

/-!
# `PolyZonotope.quadMap` keeps the factors of its argument

The image of a point of the fiber at the factor values `a` is in the fiber of `quadMap Q pZ` at `a`
followed by values of the new factors, which stand for the independent coefficients and the error
of the point (`absorbRounding_fiber`, `bilin_fiber`). The values of the new factors depend on the
point: a sum with another set over `pZ`'s factors (`exactPlus`) may use `a`, not them.

## Inputs
* `Q` – family of quadratic form matrices
* `pZ` – polynomial zonotope
* `a` – value of the dependent factors
* `x` – point

## Hypotheses
* `ha` – the factors are in the unit box
* `hx` – `x` is in the fiber at `a`

## Conclusion
* the image of the point is in the fiber at `a` and values of the new factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.quadMap_fiber (Q : Fin m → Mat 𝕋 n n) (pZ : PolyZonotope (Vec 𝕋 n))
    {a : Fin pZ.p → ℝ} (ha : ∀ k, |a k| ≤ 1) {x : Vec ℝ n} (hx : x ∈ pZ.fiber a) : -- --- CONCL ---
    ∃ γ : Fin (pZ.q + n) → ℝ, (∀ k, |γ k| ≤ 1) ∧
      Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) x
        ∈ (PolyZonotope.quadMap Q pZ).fiber (Fin.append a γ) := by -- --- PROOF ---
  obtain ⟨γ, hγ, hpt⟩ := PolyZonotope.absorbRounding_fiber pZ hx
  refine ⟨γ, hγ, ?_⟩
  have hb : ∀ k, |(Fin.append a γ : Fin (pZ.p + (pZ.q + n)) → ℝ) k| ≤ 1 :=
    Fin.addCases (fun k => by simpa using ha k) (fun k => by simpa using hγ k)
  have h := PolyZonotope.bilin_fiber Q pZ.absorbRounding pZ.absorbRounding rfl
    (a := Fin.append a γ) hb
  rw [Real.PolyZonotope.bilin_point] at h
  rw [hpt]
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
