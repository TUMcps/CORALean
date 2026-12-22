module

public import CORALean.ContSet.PolyZonotope.Float.Theorems.BilinFiber
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemToSetIffFiber
public import CORALean.ContSet.PolyZonotope.Real.Theorems.MemToSet

@[expose] public section

/-!
# `PolyZonotope.bilin` contains the exact pairing of its operands' nominal parts

Every point of the exact pairing is its nominal point at some factors, and that is in the fiber of
the float pairing at them (`bilin_fiber`). Outer only.

## Inputs
* `Q` – family of bilinear form matrices
* `pZ₁` – first polynomial zonotope
* `pZ₂` – second polynomial zonotope

## Hypotheses
* `hp` – both have the same factor count

## Conclusion
* the exact bilinear image of the nominal parts lies in the result
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       08-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise Matrix FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The exact pairing of the nominal parts lies in the float pairing: the stored generators differ
from the exact ones inside the error box. -/
theorem PolyZonotope.bilin_refines (Q : Fin m → Mat 𝕋 n n) (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n))
    (hp : pZ₁.p = pZ₂.p) : -- --- CONCL ---
    (Real.PolyZonotope.bilin (Real.PolyZonotope.quadBilin fun k => toRealMat (Q k))
        (nominal pZ₁) (nominal pZ₂) hp).toSet
      ⊆ (PolyZonotope.bilin Q pZ₁ pZ₂ hp).toSet := by -- --- PROOF ---
  intro x hx
  -- a point of the exact pairing: factors `a`, no independent coefficients
  obtain ⟨a, b, ha, -, hx⟩ := Real.PolyZonotope.mem_toSet_iff.mp hx
  refine (PolyZonotope.mem_toSet_iff_fiber _ x).mpr ⟨a, ha, ?_⟩
  convert PolyZonotope.bilin_fiber Q pZ₁ pZ₂ hp ha using 1
  funext i
  rw [hx i]
  simp only [Real.PolyZonotope.bilin, Real.PolyZonotope.point, Pi.zero_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
