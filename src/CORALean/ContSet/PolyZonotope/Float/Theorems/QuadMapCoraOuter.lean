module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.QuadMapCoraFiber

@[expose] public section

/-!
# Float `quadMapCora` encloses the quadratic image of a polynomial zonotope

Every point of the set lies in a fiber, and the quadratic image of a fiber lies in the fiber of the
result (`quadMapCora_fiber`).

## Inputs
* `Q` – quadratic form per output coordinate
* `order` – column order of CORA's constructor
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* the quadratic image of `pZ` is contained in the computed polynomial zonotope
-/

-- Authors:       Claude Opus 5.5
-- Written:       20-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix Finset FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- `{xᵀQ⁽ⁱ⁾x | x ∈ pZ} ⊆ pZ.quadMapCora Q order`. -/
theorem PolyZonotope.quadMapCora_outer (Q : Fin m → Mat 𝕋 n n)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (pZ : PolyZonotope (Vec 𝕋 n)) :
    Real.PolyZonotope.quadEval (fun k => toRealMat (Q k)) '' pZ.toSet
      ⊆ (pZ.quadMapCora Q order).toSet := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hxa⟩ := (PolyZonotope.mem_toSet_iff_fiber pZ x).mp hx
  exact (PolyZonotope.mem_toSet_iff_fiber _ _).mpr
    ⟨_, fun _ => ha _, PolyZonotope.quadMapCora_fiber Q order pZ ha hxa⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
