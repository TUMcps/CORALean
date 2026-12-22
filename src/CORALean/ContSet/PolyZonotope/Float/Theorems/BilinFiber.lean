module

public import CORALean.ContSet.PolyZonotope.Float.Definitions.Fiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.BilinGClose
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemGeneratorErrorMonomial

@[expose] public section

/-!
# `PolyZonotope.bilin` holds the exact pairing's point at the same factors

The two representations differ in their generator entries alone, and `generatorError` prices that
difference exactly as it does for `mtimes` and `quadMap`: the stored generators, rounded down,
are within `bilinGDiff` of the exact ones (`bilinG_close`), so the exact pairing's point at any
factors is the stored point plus a member of the error box.

## Inputs
* `Q` – family of bilinear form matrices
* `pZ₁` – first polynomial zonotope
* `pZ₂` – second polynomial zonotope
* `a` – value of the factors

## Hypotheses
* `hp` – both have the same factor count
* `ha` – the factors are in the unit box

## Conclusion
* the exact pairing's point at `a` is in the fiber of the result at `a`
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The exact pairing's nominal point is in the float pairing's fiber at the same factors: the
stored generators differ from the exact ones inside the error box. -/
theorem PolyZonotope.bilin_fiber (Q : Fin m → Mat 𝕋 n n) (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n))
    (hp : pZ₁.p = pZ₂.p) {a : Fin pZ₁.p → ℝ} (ha : ∀ k, |a k| ≤ 1) : -- --- CONCL ---
    (Real.PolyZonotope.bilin (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
        (nominal pZ₁) (nominal pZ₂) hp).point a
      ∈ (PolyZonotope.bilin Q pZ₁ pZ₂ hp).fiber a := by -- --- PROOF ---
  -- the stored generators' rounding against each monomial lies in the error box
  have hbox : (fun i => ∑ l,
        (Real.PolyZonotope.bilinG (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
            (nominal pZ₁) (nominal pZ₂) l i
          - toReal (PolyZonotope.bilinGDown Q pZ₁ pZ₂ i l))
            * Real.PolyZonotope.monomial (PolyZonotope.bilinE pZ₁ pZ₂ hp) a l)
      ∈ (PolyZonotope.generatorError (PolyZonotope.bilinGDiff Q pZ₁ pZ₂)).toSet :=
    PolyZonotope.mem_generatorError_monomial (PolyZonotope.bilinG_close Q pZ₁ pZ₂) ha
  refine ⟨fun j => j.elim0, fun j => j.elim0, _, hbox, ?_⟩
  funext i
  -- stored generators plus their rounding are the exact ones, monomial by monomial
  have hsum : (∑ l : Fin ((pZ₁.h + 1) * (pZ₂.h + 1)),
          toReal (PolyZonotope.bilinGDown Q pZ₁ pZ₂ i l)
        * Real.PolyZonotope.monomial (PolyZonotope.bilinE pZ₁ pZ₂ hp) a l)
      + (∑ l : Fin ((pZ₁.h + 1) * (pZ₂.h + 1)),
          (Real.PolyZonotope.bilinG (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
              (nominal pZ₁) (nominal pZ₂) l i
            - toReal (PolyZonotope.bilinGDown Q pZ₁ pZ₂ i l))
              * Real.PolyZonotope.monomial (PolyZonotope.bilinE pZ₁ pZ₂ hp) a l)
      = ∑ l : Fin ((pZ₁.h + 1) * (pZ₂.h + 1)),
          Real.PolyZonotope.bilinG (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
              (nominal pZ₁) (nominal pZ₂) l i
            * Real.PolyZonotope.monomial (PolyZonotope.bilinE pZ₁ pZ₂ hp) a l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  -- unfold both sides to their sums over the generators
  have hpt : (Real.PolyZonotope.bilin (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
      (nominal pZ₁) (nominal pZ₂) hp).point a i = ∑ l : Fin ((pZ₁.h + 1) * (pZ₂.h + 1)),
        Real.PolyZonotope.bilinG (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
            (nominal pZ₁) (nominal pZ₂) l i
          * Real.PolyZonotope.monomial (PolyZonotope.bilinE pZ₁ pZ₂ hp) a l := by
    simp only [Real.PolyZonotope.point, Real.PolyZonotope.bilin, zero_add, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hpt, ← hsum]
  simp only [Pi.add_apply, PolyZonotope.bilin, toReal_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, zero_add]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
